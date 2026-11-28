"""Run individual studies, the three follow-ups, or every independent calculation."""

import argparse
from importlib import import_module


def main():
    original = ("pulse", "field", "ising", "quantum")
    followups = ("cubic", "strip", "seven")
    topics = original + followups
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("topic", nargs="?", choices=("all", "followups", *topics), default="all")
    selected = parser.parse_args().topic
    groups = {"all": topics, "followups": followups}
    for topic in groups.get(selected, (selected,)):
        import_module(f"verify_{topic}").main()


if __name__ == "__main__":
    main()
