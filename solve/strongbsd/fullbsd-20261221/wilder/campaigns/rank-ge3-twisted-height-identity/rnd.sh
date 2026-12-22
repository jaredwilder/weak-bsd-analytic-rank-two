#!/bin/sh
# usage: rnd.sh PATTERN < round.txt
cd "/c/Users/jared/Local Sites/woocommerce-enterprise"
T="wilder:wilder-bsd-rank-ge3-twisted-height-identity"
python oracle/dmsl/marriage.py step --target "$T" > /dev/null 2>&1
python oracle/dmsl/marriage.py steer --target "$T" --kind route --json "{\"pattern\":\"$1\",\"kind\":\"route\",\"lines\":[\"apply $2; residual premise = rank-3 leading rationality\"]}" > /dev/null 2>&1
python oracle/tools/wilder/wilder.py round --slug wilder-bsd-rank-ge3-twisted-height-identity --file - 2>&1 | grep -E "^(NEXT|KERNEL|STOP|GATE|ESCALATED|REFUSED)"
