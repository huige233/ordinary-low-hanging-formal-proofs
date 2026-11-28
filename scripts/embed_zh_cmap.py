import argparse
import hashlib
import re
from pathlib import Path

import pymupdf


CMAP_SHA256 = "368b40ec05568faf323cfbbddf23c60d566bbc88e366981eb6541b026381a3b8"


def embed(source: Path, output: Path, cmap_path: Path) -> None:
    if source.resolve() == output.resolve() or output.exists():
        raise ValueError("Choose a new output path")
    cmap = cmap_path.read_bytes()
    if hashlib.sha256(cmap).hexdigest() != CMAP_SHA256:
        raise ValueError("Expected Adobe-GB1-UCS2 CMap version 9.000")

    with pymupdf.open(source) as document:
        font_ids = {font[0] for page in document for font in page.get_fonts()}
        matched = []
        get_key = document.xref_get_key
        for font_id in sorted(font_ids):
            if get_key(font_id, "Subtype")[1] != "/Type0" or get_key(font_id, "Encoding")[1] != "/Identity-H":
                continue
            name = get_key(font_id, "BaseFont")[1]
            if not re.search(r"(?:/|\+)FandolSong-(?:Regular|Bold)(?:-Identity-H)?$", name):
                continue
            child = re.fullmatch(r"\[(\d+) 0 R\]", get_key(font_id, "DescendantFonts")[1])
            if child is None:
                raise ValueError(f"Unexpected descendant font in {name}")
            collection = tuple(
                get_key(int(child[1]), "CIDSystemInfo/" + key)[1] for key in ("Registry", "Ordering", "Supplement")
            )
            if collection != ("Adobe", "GB1", "5"):
                raise ValueError(f"Unexpected character collection in {name}: {collection}")
            if get_key(font_id, "ToUnicode")[0] == "null":
                matched.append((font_id, name))
        if not matched:
            raise ValueError("No matching font is missing a ToUnicode stream")

        map_id = document.get_new_xref()
        document.update_object(map_id, "<<>>")
        document.update_stream(map_id, cmap, compress=True)
        for font_id, name in matched:
            document.xref_set_key(font_id, "ToUnicode", f"{map_id} 0 R")
            print(f"Added ToUnicode to {name}")
        document.save(output)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Embed the Unicode map for the Chinese paper's Song fonts")
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("cmap", type=Path)
    arguments = parser.parse_args()
    embed(arguments.source, arguments.output, arguments.cmap)
