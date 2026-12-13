.DEFAULT_GOAL := all

MAIN_FILES := $(wildcard ./*.lean)

DIFFS := $(shell ls | grep -e "day_.._part." | grep -o "day_.." | sort | uniq)

.PHONY: $(MAIN_FILES) $(DIFFS) README.md

$(MAIN_FILES):
	lake exe $(basename $@)

README.md:
	echo "# In Lean\n" > README.md

$(DIFFS): README.md
	../diff.sh $@ $@_part_1.lean $@_part_2.lean

all: $(MAIN_FILES) $(DIFFS)
