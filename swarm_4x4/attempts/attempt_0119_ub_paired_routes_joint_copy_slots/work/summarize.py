"""Summarize completed probes from their machine-readable count dictionaries."""
import ast
from coalesce import HERE


def fields(line):
    lo = line.index('{')
    hi = line.rindex('}')+1
    return ast.literal_eval(line[lo:hi])


def report_count(line):
    data = fields(line)
    return sum(v for k,v in data.items() if isinstance(k,tuple))


def with_prefix(filename,prefix):
    return [row for row in (HERE / filename).read_text().splitlines() if row.startswith(prefix)]


def main():
    compact=with_prefix('compact.log','total ')[-1]
    print('compact',report_count(compact), 'traces')
    for filename,prefix in [('exchange.log','summary '),('exchange_expanded.log','summary ')]:
        rows=with_prefix(filename,prefix)
        last=rows[-1]
        print(filename,len(rows),'seed screens',report_count(last),'exact allocator calls',
              fields(last)['dual add excluded above 665'],'placement rejections',
              fields(last).get(('exact',665,True),0),'ties')
    for filename,prefix in [('advance.log','summary '),('tree.log','summary ')]:
        rows=with_prefix(filename,prefix)
        if rows:
            print(filename,sum(map(report_count,rows)),'exact allocator calls',
                  sum(fields(row).get((665,True,True),0)+fields(row).get(('exact or cutoff',665,True,True),0)
                      for row in rows),'ties')
    for filename in ('pack.log','joint.log'):
        lines=with_prefix(filename,'final ')
        if lines:
            print(filename,lines[-1].split(' {',1)[0], report_count(lines[-1]),'exact allocator calls')


if __name__=='__main__':
    main()
