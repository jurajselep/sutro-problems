import json
from star_model import test
for use_checksum in (True,False):
    print(json.dumps(test([36,51,0,1738,0,0,30,21,[]],True,use_checksum,90,3)), flush=True)
