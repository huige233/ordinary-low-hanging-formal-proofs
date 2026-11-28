"""Run one study or all four with the Python standard library."""

import argparse
from importlib import import_module


def main():
    topics = ("pulse", "field", "ising", "quantum")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("topic", nargs="?", choices=("all", *topics), default="all")
    selected = parser.parse_args().topic
    for topic in topics if selected == "all" else (selected,):
        import_module(f"verify_{topic}").main()


if __name__ == "__main__":
    main()
