import sys, json
sys.path.insert(0, '/tmp/claude-0/s/057339330506/scratchpad/gen')
from emit2 import *
D = '/home/user/FTQCLean/FTQCLean/Codes/Zoo/'
groups = [
 ('Small4to8', 'Small qubit stabilizer codes on four to eight qubits',
  'The small qubit stabilizer codes of the Error Correction Zoo on four to eight qubits that the '
  'library did not yet have.',
  ['css_4_1_2','stab_4_1_2','stab_5_1_2','css_6_1_2','stab_6_1_3','bare_7_1_3','hgp_7_2_2',
   'qetc_7_2','twist_defect_7_1_3','xzzx_7_1_3','cubic_surface','stab_8_1_2','stab_8_1_3',
   'stab_8_2_2','stab_8_2_3','stab_8_3_3']),
 ('Small9to12', 'Small qubit stabilizer codes on nine to twelve qubits',
  'The small qubit stabilizer codes of the Error Correction Zoo on nine, ten and twelve qubits that '
  'the library did not yet have.',
  ['stab_9_2_3','stab_9_3_3','surface-17','stab_10_1_2','stab_10_2_3','xzzx_10_2_3','carbon',
   'css_12_1_3','stab_12_2_2']),
 ('Distance5', 'Small qubit stabilizer codes of distance five',
  'The `[[11, 1, 5]]` dodecacode and the two `[[13, 1, 5]]` cyclic codes of the Error Correction '
  'Zoo. Their distance is certified by enumerating every Pauli operator of weight at most four.',
  ['stab_11_1_5','quad_residue_13_1_5','stab_13_1_5']),
 ('Small14to22', 'Small qubit stabilizer codes on fourteen to twenty-two qubits',
  'The small qubit stabilizer codes of the Error Correction Zoo on fourteen to twenty-two qubits '
  'that the library did not yet have.',
  ['phantom_14_3_3','rhombic_dodecahedron_surface','stab_15_4_3','stab_15_6_3','biplane_16_4_4',
   'copycup_16_6_4','quantum_dodecahedron','stab_16_4_4','stab_18_2_5','stab_22_8_4']),
]
allinfo = {}
for name, title, intro, ids in groups:
    infos = emit_file(D + name + '.lean', title, '\n'.join(wrap_doc(intro)[4:].split('\n')), ids)
    for i in infos: i['file'] = name
    allinfo[name] = infos
json.dump(allinfo, open('infos.json', 'w'), indent=1, default=str)
