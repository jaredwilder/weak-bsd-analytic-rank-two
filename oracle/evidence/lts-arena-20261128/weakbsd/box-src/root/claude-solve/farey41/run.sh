S=/root/work/shared/weakbsd-solve-gpt
source $S/GPT6_CLAUDE_DIRECT_COMPLEX_MANIN_20261202_2010/ENV.sh
cd $BSD_REPO
time lake env lean /root/claude-solve/farey41/E41Chi41Farey.lean
