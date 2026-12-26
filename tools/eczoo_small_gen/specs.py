import sys
sys.path.insert(0, '/tmp/claude-0/s/057339330506/scratchpad/gen')
import extract_lib
ROOT = '/tmp/claude-0/s/057339330506/scratchpad/eczoo/data/codes/quantum/qubits/small_distance'
TAB = extract_lib.load(ROOT)

def cyc(s, m):
    n = len(s)
    return [s[n - i:] + s[:n - i] for i in range(m)]

# id, namespace, n, k, d (Zoo), generator source, tableau index or explicit rows, self-dual flag
SPECS = [
 dict(id='css_4_1_2', ns='LNCY412', zoo=(4,1,2), src='Leung, Nielsen, Chuang and Yamamoto, arXiv:quant-ph/9704002'),
 dict(id='stab_4_1_2', ns='TwistDefect412', zoo=(4,1,2), src='Bombin, arXiv:quant-ph/0512170 (twist-defect surface code); tableau of arXiv:2406.09951'),
 dict(id='stab_5_1_2', ns='RotatedSurface512', zoo=(5,1,2), src='the rotated surface code of arXiv:2406.09951 and arXiv:2112.01446'),
 dict(id='css_6_1_2', ns='SemiSelfDual612', zoo=(6,1,2), src='arXiv:2507.10519'),
 dict(id='stab_6_1_3', ns='SixQubit613', zoo=(6,1,3), src='Calderbank, Rains, Shor and Sloane, arXiv:quant-ph/9608006'),
 dict(id='bare_7_1_3', ns='Bare713', zoo=(7,1,3), src='Li, Miller, Chamberland and Brown (bare ancilla code), arXiv:1702.01155'),
 dict(id='hgp_7_2_2', ns='HGPPhantom722', zoo=(7,2,2), src='arXiv:2601.20927'),
 dict(id='qetc_7_2', ns='QETC722', zoo=(7,2,2), src='arXiv:2310.10278'),
 dict(id='twist_defect_7_1_3', ns='TwistDefect713', zoo=(7,1,3), src='Yoder and Kim, arXiv:1612.04795'),
 dict(id='xzzx_7_1_3', ns='XZZXCyclic713', zoo=(7,1,3), src='arXiv:1703.08179'),
 dict(id='cubic_surface', ns='CubeSurface832', zoo=(8,3,2), src='the surface code on the cube, arXiv:2010.06628 and arXiv:1004.1838'),
 dict(id='stab_8_1_2', ns='ShenWangCao812', zoo=(8,1,2), src='Shen, Wang and Cao, arXiv:2310.19538'),
 dict(id='stab_8_1_3', ns='PermHadamard813', zoo=(8,1,3), src='arXiv:2609.19250: the first six cyclic shifts of IIXXIYXZ and X on all eight qubits (taken here with sign +1)',
      rows=cyc('IIXXIYXZ', 6) + ['XXXXXXXX']),
 dict(id='stab_8_2_2', ns='ProjPlaneColor822', zoo=(8,2,2), src='arXiv:1906.11394'),
 dict(id='stab_8_2_3', ns='Hermitian823', zoo=(8,2,3), src='arXiv:2008.05051'),
 dict(id='stab_8_3_3', ns='Gottesman833', zoo=(8,3,3), src='Gottesman, arXiv:quant-ph/9604038'),
 dict(id='stab_9_2_3', ns='AutMaximal923', zoo=(9,2,3), src='arXiv:2609.19250'),
 dict(id='stab_9_3_3', ns='Quadric933', zoo=(9,3,3), src='the quadric code, doi:10.1137/S0895480104441085'),
 dict(id='surface-17', ns='Surface17', zoo=(9,1,3), src='Tomita and Svore, arXiv:1404.3747'),
 dict(id='stab_10_1_2', ns='VasmerKubica1012', zoo=(10,1,2), src='Vasmer and Kubica, arXiv:2112.01446'),
 dict(id='stab_10_2_3', ns='BinarizedGalois1023', zoo=(10,2,3), src='arXiv:2601.20927'),
 dict(id='xzzx_10_2_3', ns='RotatedToric1023', zoo=(10,2,3), src='arXiv:1202.0928 and arXiv:1108.5490'),
 dict(id='stab_11_1_5', ns='Dodecacode1115', zoo=(11,1,5), src='Calderbank, Rains, Shor and Sloane, arXiv:quant-ph/9608006'),
 dict(id='carbon', ns='Carbon1224', zoo=(12,2,4), src='arXiv:2404.02280'),
 dict(id='css_12_1_3', ns='CE1213', zoo=(12,1,3), src='arXiv:2507.10395'),
 dict(id='stab_12_2_2', ns='CSS1222', zoo=(12,2,2), src='arXiv:2303.15615'),
 dict(id='quad_residue_13_1_5', ns='QuantumQR1315', zoo=(13,1,5), src='the twelve cyclic shifts of XXZZIZIIIZIZZ, Calderbank, Rains, Shor and Sloane, arXiv:quant-ph/9704019',
      rows=cyc('XXZZIZIIIZIZZ', 12)),
 dict(id='stab_13_1_5', ns='TwistedToric1315', zoo=(13,1,5), src='the twelve cyclic shifts of XIZZIXIIIIIII, Kovalev and Pryadko, arXiv:1108.5490',
      rows=cyc('XIZZIXIIIIIII', 12)),
 dict(id='phantom_14_3_3', ns='CEPhantom1433', zoo=(14,3,3), src='arXiv:2507.10395'),
 dict(id='rhombic_dodecahedron_surface', ns='RhombicDodecahedron1433', zoo=(14,3,3), src='arXiv:2010.06628'),
 dict(id='stab_15_4_3', ns='HammingSubcode1543', zoo=(15,4,3), src='arXiv:2608.05688'),
 dict(id='stab_15_6_3', ns='HammingSubcode1563', zoo=(15,6,3), src='Grassl and Roetteler, arXiv:1302.1035'),
 dict(id='biplane_16_4_4', ns='Biplane1644', zoo=(16,4,4), src='arXiv:2608.05688'),
 dict(id='copycup_16_6_4', ns='CopyCup1664', zoo=(16,6,4), src='arXiv:2602.23307'),
 dict(id='quantum_dodecahedron', ns='Dodecahedral1643', zoo=(16,4,3), src='arXiv:2411.14448'),
 dict(id='stab_16_4_4', ns='TwistedColor1644', zoo=(16,4,4), src='arXiv:2112.03785'),
 dict(id='stab_18_2_5', ns='BCC1825', zoo=(18,2,5), src='arXiv:2509.06865'),
 dict(id='stab_22_8_4', ns='GrasslRoetteler2284', zoo=(22,8,4), src='Grassl and Roetteler, arXiv:1302.1035', selfdual=True),
]

def rows_of(sp):
    if 'rows' in sp: return sp['rows']
    m = TAB[sp['id']][sp.get('tab', 0)]
    rows = [''.join(r) for r in m]
    if sp.get('selfdual'):
        rows = rows + [r.replace('Z', 'X') for r in rows] if 'Z' in rows[0] else rows + [r.replace('X','Z') for r in rows]
    return rows
