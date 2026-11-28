# Atom counts for the physical comparison. Sources in comments; see notes/REPORT.md.
from math import pi, log10, log2
mp = 1.67262192e-27      # proton mass, kg (CODATA 2018)
mu = 1.66053907e-27      # atomic mass unit, kg (CODATA 2018)
# Sun: IAU 2015 nominal GM_sun / G gives 1.9884e30 kg; protosolar mass fractions X, Y, Z (Asplund et al. 2009)
Msun = 1.9884e30; X, Y, Z = 0.7154, 0.2703, 0.0142
sun = Msun/mu*(X/1.008 + Y/4.0026 + Z/16.0)
# Earth: mass 5.9722e24 kg (IAU 2015 / CODATA), mean atomic mass of bulk Earth ~ 25.5 u (from McDonough 2003 composition, estimate)
earth = 5.9722e24/(25.5*mu)
# Observable universe: Planck 2018 Omega_b h^2 = 0.02237, H0 = 67.4 km/s/Mpc, comoving radius 46.5 Gly; baryons as H + He (Y = 0.245)
G = 6.67430e-11; H0 = 67.4e3/3.0857e22; h = 0.674
rho_c = 3*H0**2/(8*pi*G); rho_b = 0.02237/h**2*rho_c
R = 46.5e9*9.4607e15
Mb = rho_b*4/3*pi*R**3
universe = Mb/mu*((1-0.245)/1.008 + 0.245/4.0026)
for n, v in [('earth', earth), ('sun', sun), ('universe', universe)]:
    print(f'{n}: {v:.3e} atoms, log2 = {log2(v):.1f}, log10 = {log10(v):.2f}')
