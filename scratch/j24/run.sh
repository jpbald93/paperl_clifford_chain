#!/bin/bash
export PATH=$HOME/.elan/bin:$PATH
cd ~/paperL_jack
LP=$(lake env printenv LEAN_PATH)
LEAN_PATH=$LP:$HOME/paperL_jack/scratch/j24 timeout 900 lean "$@"
