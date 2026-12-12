import json
near=json.load(open('data/near8.json'))
full=json.load(open('data/planes8.json'))
assert len(near)==79968 and len(full)==380
for row in near:print(*row)
for row in full:print(*(sum(1<<x for x in pair) for pair in row))
