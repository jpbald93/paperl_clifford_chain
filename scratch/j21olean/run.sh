#!/bin/bash
# usage: run.sh FILE.lean   (from project root)
export PATH=$HOME/.elan/bin:$PATH
cd ~/paperL_jack
LP=$(lake env printenv LEAN_PATH)
LEAN_PATH=$LP:$HOME/paperL_jack/scratch/j21olean timeout 900 lean "$@"
