import BinBlock0000
import BinBlock0010
import BinBlock0020
import BinBlock0030
import BinBlock0040
import BinBlock0050
import BinBlock0060
import BinBlock0070
import BinBlock0080
import BinBlock0090
import BinBlock0100
import BinBlock0110
import BinBlock0120
import BinBlock0130
import BinBlock0140
import BinBlock0150
import BinBlock0160
import BinBlock0170
import BinBlock0180
import BinBlock0190
import BinBlock0200
import BinBlock0210
import BinBlock0220
import BinBlock0230
import BinBlock0240
import BinBlock0250
import BinBlock0260
import BinBlock0270
import BinBlock0280
import BinBlock0290
import BinBlock0300
import BinBlock0310
import BinBlock0320
import BinBlock0330
import BinBlock0340
import BinBlock0350
import BinBlock0360
import BinBlock0370
import BinBlock0380
import BinBlock0390
import BinBlock0400
import BinBlock0410
import BinBlock0420
import BinBlock0430
import BinBlock0440
import BinBlock0450
import BinBlock0460
import BinBlock0470
import BinBlock0480
import BinBlock0490
import BinBlock0500
import BinBlock0510
import BinBlock0520
import BinBlock0530
import BinBlock0540
import BinBlock0550
import BinBlock0560
import BinBlock0570
import BinBlock0580
import BinBlock0590
import BinBlock0600
import BinBlock0610
import BinBlock0620
import BinBlock0630
import BinBlock0640
import BinBlock0650
import BinBlock0660
import BinBlock0670
import BinBlock0680
import BinBlock0690
import BinBlock0700
import BinBlock0710
import BinBlock0720
import BinBlock0730
import BinBlock0740
import BinBlock0750
import BinBlock0760
import BinBlock0770
import BinBlock0780
import BinBlock0790
import BinBlock0800
import BinBlock0810
import BinBlock0820
import BinBlock0830
import BinBlock0840
import BinBlock0850
import BinBlock0860
import BinBlock0870
import BinBlock0880
import BinBlock0890
import BinBlock0900
import BinBlock0910
import BinBlock0920
import BinBlock0930
import BinBlock0940
import BinBlock0950
import BinBlock0960
import BinBlock0970
import BinBlock0980
import BinBlock0990
import BinBlock1000
import BinBlock1010
import BinBlock1020
import BinBlock1030
import BinBlock1040
import BinBlock1050
import BinBlock1060
import BinBlock1070
import BinBlock1080
import BinBlock1090
import BinBlock1100
import BinBlock1110
import BinBlock1120
import BinBlock1130
import BinBlock1140
import BinBlock1150
import BinBlock1160
import BinBlock1170
import BinBlock1180
import BinBlock1190
import BinBlock1200
import BinBlock1210
import BinBlock1220
import BinBlock1230
import BinBlock1240
import BinBlock1250
import BinBlock1260
import BinBlock1270
import BinBlock1280
import BinBlock1290
import BinBlock1300
import BinBlock1310
import BinBlock1320
import BinBlock1330
import BinBlock1340
import BinBlock1350
import BinBlock1360
import BinBlock1370
import BinBlock1380
import BinBlock1390
import BinBlock1400
import BinBlock1410
import BinBlock1420
import BinBlock1430
import BinBlock1440
import BinBlock1450
import BinBlock1460
import BinBlock1470
import BinBlock1480
import BinBlock1490
import BinBlock1500
import BinBlock1510
import BinBlock1520
import BinBlock1530
import BinBlock1540
import BinBlock1550
import BinBlock1560
import BinBlock1570
import BinBlock1580
import BinBlock1590
import BinBlock1600
import BinBlock1610
import BinBlock1620
import BinBlock1630
import BinBlock1640
import BinBlock1650
import BinBlock1660
import BinBlock1670
import BinBlock1680
import BinBlock1690
import BinBlock1700
import BinBlock1710
import BinBlock1720
import BinBlock1730
import BinBlock1740
import BinBlock1750
import BinBlock1760
import BinBlock1770
import BinBlock1780
import BinBlock1790
import BinBlock1800
import BinBlock1810
import BinBlock1820
import BinBlock1830
import BinBlock1840
import BinBlock1850
import BinBlock1860
import BinBlock1870
import BinBlock1880
import BinBlock1890
import BinBlock1900
import BinBlock1910
import BinBlock1920
import BinBlock1930
import BinBlock1940
import BinBlock1950
import BinBlock1960
import BinBlock1970
import BinBlock1980
import BinBlock1990
import BinBlock2000
namespace CrossCloseLattice
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem suffix_2000 : blockSum 2000 1 = (0:ℤ) := by
  exact block_2000
theorem suffix_1990 : blockSum 1990 11 = (3062:ℤ) := by
  change blockSum 1990 (10+1) = _
  rw [blockSplit,block_1990]
  rw [show (1990+10:ℕ)=2000 by decide,suffix_2000]
  norm_num
theorem suffix_1980 : blockSum 1980 21 = (4195:ℤ) := by
  change blockSum 1980 (10+11) = _
  rw [blockSplit,block_1980]
  rw [show (1980+10:ℕ)=1990 by decide,suffix_1990]
  norm_num
theorem suffix_1970 : blockSum 1970 31 = (-3350:ℤ) := by
  change blockSum 1970 (10+21) = _
  rw [blockSplit,block_1970]
  rw [show (1970+10:ℕ)=1980 by decide,suffix_1980]
  norm_num
theorem suffix_1960 : blockSum 1960 41 = (-48125:ℤ) := by
  change blockSum 1960 (10+31) = _
  rw [blockSplit,block_1960]
  rw [show (1960+10:ℕ)=1970 by decide,suffix_1970]
  norm_num
theorem suffix_1950 : blockSum 1950 51 = (-16764:ℤ) := by
  change blockSum 1950 (10+41) = _
  rw [blockSplit,block_1950]
  rw [show (1950+10:ℕ)=1960 by decide,suffix_1960]
  norm_num
theorem suffix_1940 : blockSum 1940 61 = (-99465:ℤ) := by
  change blockSum 1940 (10+51) = _
  rw [blockSplit,block_1940]
  rw [show (1940+10:ℕ)=1950 by decide,suffix_1950]
  norm_num
theorem suffix_1930 : blockSum 1930 71 = (-124070:ℤ) := by
  change blockSum 1930 (10+61) = _
  rw [blockSplit,block_1930]
  rw [show (1930+10:ℕ)=1940 by decide,suffix_1940]
  norm_num
theorem suffix_1920 : blockSum 1920 81 = (192226:ℤ) := by
  change blockSum 1920 (10+71) = _
  rw [blockSplit,block_1920]
  rw [show (1920+10:ℕ)=1930 by decide,suffix_1930]
  norm_num
theorem suffix_1910 : blockSum 1910 91 = (326001:ℤ) := by
  change blockSum 1910 (10+81) = _
  rw [blockSplit,block_1910]
  rw [show (1910+10:ℕ)=1920 by decide,suffix_1920]
  norm_num
theorem suffix_1900 : blockSum 1900 101 = (377927:ℤ) := by
  change blockSum 1900 (10+91) = _
  rw [blockSplit,block_1900]
  rw [show (1900+10:ℕ)=1910 by decide,suffix_1910]
  norm_num
theorem suffix_1890 : blockSum 1890 111 = (44555:ℤ) := by
  change blockSum 1890 (10+101) = _
  rw [blockSplit,block_1890]
  rw [show (1890+10:ℕ)=1900 by decide,suffix_1900]
  norm_num
theorem suffix_1880 : blockSum 1880 121 = (-855454:ℤ) := by
  change blockSum 1880 (10+111) = _
  rw [blockSplit,block_1880]
  rw [show (1880+10:ℕ)=1890 by decide,suffix_1890]
  norm_num
theorem suffix_1870 : blockSum 1870 131 = (-1425155:ℤ) := by
  change blockSum 1870 (10+121) = _
  rw [blockSplit,block_1870]
  rw [show (1870+10:ℕ)=1880 by decide,suffix_1880]
  norm_num
theorem suffix_1860 : blockSum 1860 141 = (-1709071:ℤ) := by
  change blockSum 1860 (10+131) = _
  rw [blockSplit,block_1860]
  rw [show (1860+10:ℕ)=1870 by decide,suffix_1870]
  norm_num
theorem suffix_1850 : blockSum 1850 151 = (-2822634:ℤ) := by
  change blockSum 1850 (10+141) = _
  rw [blockSplit,block_1850]
  rw [show (1850+10:ℕ)=1860 by decide,suffix_1860]
  norm_num
theorem suffix_1840 : blockSum 1840 161 = (-2570797:ℤ) := by
  change blockSum 1840 (10+151) = _
  rw [blockSplit,block_1840]
  rw [show (1840+10:ℕ)=1850 by decide,suffix_1850]
  norm_num
theorem suffix_1830 : blockSum 1830 171 = (-6613103:ℤ) := by
  change blockSum 1830 (10+161) = _
  rw [blockSplit,block_1830]
  rw [show (1830+10:ℕ)=1840 by decide,suffix_1840]
  norm_num
theorem suffix_1820 : blockSum 1820 181 = (-9655707:ℤ) := by
  change blockSum 1820 (10+171) = _
  rw [blockSplit,block_1820]
  rw [show (1820+10:ℕ)=1830 by decide,suffix_1830]
  norm_num
theorem suffix_1810 : blockSum 1810 191 = (-8345805:ℤ) := by
  change blockSum 1810 (10+181) = _
  rw [blockSplit,block_1810]
  rw [show (1810+10:ℕ)=1820 by decide,suffix_1820]
  norm_num
theorem suffix_1800 : blockSum 1800 201 = (-1695320:ℤ) := by
  change blockSum 1800 (10+191) = _
  rw [blockSplit,block_1800]
  rw [show (1800+10:ℕ)=1810 by decide,suffix_1810]
  norm_num
theorem suffix_1790 : blockSum 1790 211 = (-1463160:ℤ) := by
  change blockSum 1790 (10+201) = _
  rw [blockSplit,block_1790]
  rw [show (1790+10:ℕ)=1800 by decide,suffix_1800]
  norm_num
theorem suffix_1780 : blockSum 1780 221 = (-4781572:ℤ) := by
  change blockSum 1780 (10+211) = _
  rw [blockSplit,block_1780]
  rw [show (1780+10:ℕ)=1790 by decide,suffix_1790]
  norm_num
theorem suffix_1770 : blockSum 1770 231 = (-21547732:ℤ) := by
  change blockSum 1770 (10+221) = _
  rw [blockSplit,block_1770]
  rw [show (1770+10:ℕ)=1780 by decide,suffix_1780]
  norm_num
theorem suffix_1760 : blockSum 1760 241 = (-15185949:ℤ) := by
  change blockSum 1760 (10+231) = _
  rw [blockSplit,block_1760]
  rw [show (1760+10:ℕ)=1770 by decide,suffix_1770]
  norm_num
theorem suffix_1750 : blockSum 1750 251 = (-15293093:ℤ) := by
  change blockSum 1750 (10+241) = _
  rw [blockSplit,block_1750]
  rw [show (1750+10:ℕ)=1760 by decide,suffix_1760]
  norm_num
theorem suffix_1740 : blockSum 1740 261 = (10948288:ℤ) := by
  change blockSum 1740 (10+251) = _
  rw [blockSplit,block_1740]
  rw [show (1740+10:ℕ)=1750 by decide,suffix_1750]
  norm_num
theorem suffix_1730 : blockSum 1730 271 = (-29215018:ℤ) := by
  change blockSum 1730 (10+261) = _
  rw [blockSplit,block_1730]
  rw [show (1730+10:ℕ)=1740 by decide,suffix_1740]
  norm_num
theorem suffix_1720 : blockSum 1720 281 = (-12609908:ℤ) := by
  change blockSum 1720 (10+271) = _
  rw [blockSplit,block_1720]
  rw [show (1720+10:ℕ)=1730 by decide,suffix_1730]
  norm_num
theorem suffix_1710 : blockSum 1710 291 = (14405576:ℤ) := by
  change blockSum 1710 (10+281) = _
  rw [blockSplit,block_1710]
  rw [show (1710+10:ℕ)=1720 by decide,suffix_1720]
  norm_num
theorem suffix_1700 : blockSum 1700 301 = (35921943:ℤ) := by
  change blockSum 1700 (10+291) = _
  rw [blockSplit,block_1700]
  rw [show (1700+10:ℕ)=1710 by decide,suffix_1710]
  norm_num
theorem suffix_1690 : blockSum 1690 311 = (10328201:ℤ) := by
  change blockSum 1690 (10+301) = _
  rw [blockSplit,block_1690]
  rw [show (1690+10:ℕ)=1700 by decide,suffix_1700]
  norm_num
theorem suffix_1680 : blockSum 1680 321 = (-44830370:ℤ) := by
  change blockSum 1680 (10+311) = _
  rw [blockSplit,block_1680]
  rw [show (1680+10:ℕ)=1690 by decide,suffix_1690]
  norm_num
theorem suffix_1670 : blockSum 1670 331 = (-71539802:ℤ) := by
  change blockSum 1670 (10+321) = _
  rw [blockSplit,block_1670]
  rw [show (1670+10:ℕ)=1680 by decide,suffix_1680]
  norm_num
theorem suffix_1660 : blockSum 1660 341 = (-200690249:ℤ) := by
  change blockSum 1660 (10+331) = _
  rw [blockSplit,block_1660]
  rw [show (1660+10:ℕ)=1670 by decide,suffix_1670]
  norm_num
theorem suffix_1650 : blockSum 1650 351 = (-285402313:ℤ) := by
  change blockSum 1650 (10+341) = _
  rw [blockSplit,block_1650]
  rw [show (1650+10:ℕ)=1660 by decide,suffix_1660]
  norm_num
theorem suffix_1640 : blockSum 1640 361 = (-290268987:ℤ) := by
  change blockSum 1640 (10+351) = _
  rw [blockSplit,block_1640]
  rw [show (1640+10:ℕ)=1650 by decide,suffix_1650]
  norm_num
theorem suffix_1630 : blockSum 1630 371 = (-358982702:ℤ) := by
  change blockSum 1630 (10+361) = _
  rw [blockSplit,block_1630]
  rw [show (1630+10:ℕ)=1640 by decide,suffix_1640]
  norm_num
theorem suffix_1620 : blockSum 1620 381 = (-575765732:ℤ) := by
  change blockSum 1620 (10+371) = _
  rw [blockSplit,block_1620]
  rw [show (1620+10:ℕ)=1630 by decide,suffix_1630]
  norm_num
theorem suffix_1610 : blockSum 1610 391 = (-320061053:ℤ) := by
  change blockSum 1610 (10+381) = _
  rw [blockSplit,block_1610]
  rw [show (1610+10:ℕ)=1620 by decide,suffix_1620]
  norm_num
theorem suffix_1600 : blockSum 1600 401 = (-345646003:ℤ) := by
  change blockSum 1600 (10+391) = _
  rw [blockSplit,block_1600]
  rw [show (1600+10:ℕ)=1610 by decide,suffix_1610]
  norm_num
theorem suffix_1590 : blockSum 1590 411 = (-390376413:ℤ) := by
  change blockSum 1590 (10+401) = _
  rw [blockSplit,block_1590]
  rw [show (1590+10:ℕ)=1600 by decide,suffix_1600]
  norm_num
theorem suffix_1580 : blockSum 1580 421 = (-412322851:ℤ) := by
  change blockSum 1580 (10+411) = _
  rw [blockSplit,block_1580]
  rw [show (1580+10:ℕ)=1590 by decide,suffix_1590]
  norm_num
theorem suffix_1570 : blockSum 1570 431 = (164767020:ℤ) := by
  change blockSum 1570 (10+421) = _
  rw [blockSplit,block_1570]
  rw [show (1570+10:ℕ)=1580 by decide,suffix_1580]
  norm_num
theorem suffix_1560 : blockSum 1560 441 = (168805303:ℤ) := by
  change blockSum 1560 (10+431) = _
  rw [blockSplit,block_1560]
  rw [show (1560+10:ℕ)=1570 by decide,suffix_1570]
  norm_num
theorem suffix_1550 : blockSum 1550 451 = (769111392:ℤ) := by
  change blockSum 1550 (10+441) = _
  rw [blockSplit,block_1550]
  rw [show (1550+10:ℕ)=1560 by decide,suffix_1560]
  norm_num
theorem suffix_1540 : blockSum 1540 461 = (1696576536:ℤ) := by
  change blockSum 1540 (10+451) = _
  rw [blockSplit,block_1540]
  rw [show (1540+10:ℕ)=1550 by decide,suffix_1550]
  norm_num
theorem suffix_1530 : blockSum 1530 471 = (669910470:ℤ) := by
  change blockSum 1530 (10+461) = _
  rw [blockSplit,block_1530]
  rw [show (1530+10:ℕ)=1540 by decide,suffix_1540]
  norm_num
theorem suffix_1520 : blockSum 1520 481 = (649712582:ℤ) := by
  change blockSum 1520 (10+471) = _
  rw [blockSplit,block_1520]
  rw [show (1520+10:ℕ)=1530 by decide,suffix_1530]
  norm_num
theorem suffix_1510 : blockSum 1510 491 = (-684705164:ℤ) := by
  change blockSum 1510 (10+481) = _
  rw [blockSplit,block_1510]
  rw [show (1510+10:ℕ)=1520 by decide,suffix_1520]
  norm_num
theorem suffix_1500 : blockSum 1500 501 = (-900211403:ℤ) := by
  change blockSum 1500 (10+491) = _
  rw [blockSplit,block_1500]
  rw [show (1500+10:ℕ)=1510 by decide,suffix_1510]
  norm_num
theorem suffix_1490 : blockSum 1490 511 = (-502349603:ℤ) := by
  change blockSum 1490 (10+501) = _
  rw [blockSplit,block_1490]
  rw [show (1490+10:ℕ)=1500 by decide,suffix_1500]
  norm_num
theorem suffix_1480 : blockSum 1480 521 = (1454417991:ℤ) := by
  change blockSum 1480 (10+511) = _
  rw [blockSplit,block_1480]
  rw [show (1480+10:ℕ)=1490 by decide,suffix_1490]
  norm_num
theorem suffix_1470 : blockSum 1470 531 = (645857664:ℤ) := by
  change blockSum 1470 (10+521) = _
  rw [blockSplit,block_1470]
  rw [show (1470+10:ℕ)=1480 by decide,suffix_1480]
  norm_num
theorem suffix_1460 : blockSum 1460 541 = (1960644708:ℤ) := by
  change blockSum 1460 (10+531) = _
  rw [blockSplit,block_1460]
  rw [show (1460+10:ℕ)=1470 by decide,suffix_1470]
  norm_num
theorem suffix_1450 : blockSum 1450 551 = (-2577761142:ℤ) := by
  change blockSum 1450 (10+541) = _
  rw [blockSplit,block_1450]
  rw [show (1450+10:ℕ)=1460 by decide,suffix_1460]
  norm_num
theorem suffix_1440 : blockSum 1440 561 = (-79109231:ℤ) := by
  change blockSum 1440 (10+551) = _
  rw [blockSplit,block_1440]
  rw [show (1440+10:ℕ)=1450 by decide,suffix_1450]
  norm_num
theorem suffix_1430 : blockSum 1430 571 = (1182069125:ℤ) := by
  change blockSum 1430 (10+561) = _
  rw [blockSplit,block_1430]
  rw [show (1430+10:ℕ)=1440 by decide,suffix_1440]
  norm_num
theorem suffix_1420 : blockSum 1420 581 = (-426165062:ℤ) := by
  change blockSum 1420 (10+571) = _
  rw [blockSplit,block_1420]
  rw [show (1420+10:ℕ)=1430 by decide,suffix_1430]
  norm_num
theorem suffix_1410 : blockSum 1410 591 = (-264644398:ℤ) := by
  change blockSum 1410 (10+581) = _
  rw [blockSplit,block_1410]
  rw [show (1410+10:ℕ)=1420 by decide,suffix_1420]
  norm_num
theorem suffix_1400 : blockSum 1400 601 = (62654608:ℤ) := by
  change blockSum 1400 (10+591) = _
  rw [blockSplit,block_1400]
  rw [show (1400+10:ℕ)=1410 by decide,suffix_1410]
  norm_num
theorem suffix_1390 : blockSum 1390 611 = (5354331739:ℤ) := by
  change blockSum 1390 (10+601) = _
  rw [blockSplit,block_1390]
  rw [show (1390+10:ℕ)=1400 by decide,suffix_1400]
  norm_num
theorem suffix_1380 : blockSum 1380 621 = (3465891282:ℤ) := by
  change blockSum 1380 (10+611) = _
  rw [blockSplit,block_1380]
  rw [show (1380+10:ℕ)=1390 by decide,suffix_1390]
  norm_num
theorem suffix_1370 : blockSum 1370 631 = (4973015829:ℤ) := by
  change blockSum 1370 (10+621) = _
  rw [blockSplit,block_1370]
  rw [show (1370+10:ℕ)=1380 by decide,suffix_1380]
  norm_num
theorem suffix_1360 : blockSum 1360 641 = (-7601685277:ℤ) := by
  change blockSum 1360 (10+631) = _
  rw [blockSplit,block_1360]
  rw [show (1360+10:ℕ)=1370 by decide,suffix_1370]
  norm_num
theorem suffix_1350 : blockSum 1350 651 = (13872191171:ℤ) := by
  change blockSum 1350 (10+641) = _
  rw [blockSplit,block_1350]
  rw [show (1350+10:ℕ)=1360 by decide,suffix_1360]
  norm_num
theorem suffix_1340 : blockSum 1340 661 = (12511305648:ℤ) := by
  change blockSum 1340 (10+651) = _
  rw [blockSplit,block_1340]
  rw [show (1340+10:ℕ)=1350 by decide,suffix_1350]
  norm_num
theorem suffix_1330 : blockSum 1330 671 = (20006541811:ℤ) := by
  change blockSum 1330 (10+661) = _
  rw [blockSplit,block_1330]
  rw [show (1330+10:ℕ)=1340 by decide,suffix_1340]
  norm_num
theorem suffix_1320 : blockSum 1320 681 = (9488713791:ℤ) := by
  change blockSum 1320 (10+671) = _
  rw [blockSplit,block_1320]
  rw [show (1320+10:ℕ)=1330 by decide,suffix_1330]
  norm_num
theorem suffix_1310 : blockSum 1310 691 = (11394102649:ℤ) := by
  change blockSum 1310 (10+681) = _
  rw [blockSplit,block_1310]
  rw [show (1310+10:ℕ)=1320 by decide,suffix_1320]
  norm_num
theorem suffix_1300 : blockSum 1300 701 = (6402803125:ℤ) := by
  change blockSum 1300 (10+691) = _
  rw [blockSplit,block_1300]
  rw [show (1300+10:ℕ)=1310 by decide,suffix_1310]
  norm_num
theorem suffix_1290 : blockSum 1290 711 = (25558190287:ℤ) := by
  change blockSum 1290 (10+701) = _
  rw [blockSplit,block_1290]
  rw [show (1290+10:ℕ)=1300 by decide,suffix_1300]
  norm_num
theorem suffix_1280 : blockSum 1280 721 = (21403535619:ℤ) := by
  change blockSum 1280 (10+711) = _
  rw [blockSplit,block_1280]
  rw [show (1280+10:ℕ)=1290 by decide,suffix_1290]
  norm_num
theorem suffix_1270 : blockSum 1270 731 = (31723869601:ℤ) := by
  change blockSum 1270 (10+721) = _
  rw [blockSplit,block_1270]
  rw [show (1270+10:ℕ)=1280 by decide,suffix_1280]
  norm_num
theorem suffix_1260 : blockSum 1260 741 = (20332651917:ℤ) := by
  change blockSum 1260 (10+731) = _
  rw [blockSplit,block_1260]
  rw [show (1260+10:ℕ)=1270 by decide,suffix_1270]
  norm_num
theorem suffix_1250 : blockSum 1250 751 = (65959192336:ℤ) := by
  change blockSum 1250 (10+741) = _
  rw [blockSplit,block_1250]
  rw [show (1250+10:ℕ)=1260 by decide,suffix_1260]
  norm_num
theorem suffix_1240 : blockSum 1240 761 = (92024632244:ℤ) := by
  change blockSum 1240 (10+751) = _
  rw [blockSplit,block_1240]
  rw [show (1240+10:ℕ)=1250 by decide,suffix_1250]
  norm_num
theorem suffix_1230 : blockSum 1230 771 = (38663261319:ℤ) := by
  change blockSum 1230 (10+761) = _
  rw [blockSplit,block_1230]
  rw [show (1230+10:ℕ)=1240 by decide,suffix_1240]
  norm_num
theorem suffix_1220 : blockSum 1220 781 = (43676977713:ℤ) := by
  change blockSum 1220 (10+771) = _
  rw [blockSplit,block_1220]
  rw [show (1220+10:ℕ)=1230 by decide,suffix_1230]
  norm_num
theorem suffix_1210 : blockSum 1210 791 = (41995256739:ℤ) := by
  change blockSum 1210 (10+781) = _
  rw [blockSplit,block_1210]
  rw [show (1210+10:ℕ)=1220 by decide,suffix_1220]
  norm_num
theorem suffix_1200 : blockSum 1200 801 = (14759260444:ℤ) := by
  change blockSum 1200 (10+791) = _
  rw [blockSplit,block_1200]
  rw [show (1200+10:ℕ)=1210 by decide,suffix_1210]
  norm_num
theorem suffix_1190 : blockSum 1190 811 = (113740695973:ℤ) := by
  change blockSum 1190 (10+801) = _
  rw [blockSplit,block_1190]
  rw [show (1190+10:ℕ)=1200 by decide,suffix_1200]
  norm_num
theorem suffix_1180 : blockSum 1180 821 = (-27216852831:ℤ) := by
  change blockSum 1180 (10+811) = _
  rw [blockSplit,block_1180]
  rw [show (1180+10:ℕ)=1190 by decide,suffix_1190]
  norm_num
theorem suffix_1170 : blockSum 1170 831 = (-49216489531:ℤ) := by
  change blockSum 1170 (10+821) = _
  rw [blockSplit,block_1170]
  rw [show (1170+10:ℕ)=1180 by decide,suffix_1180]
  norm_num
theorem suffix_1160 : blockSum 1160 841 = (34709971227:ℤ) := by
  change blockSum 1160 (10+831) = _
  rw [blockSplit,block_1160]
  rw [show (1160+10:ℕ)=1170 by decide,suffix_1170]
  norm_num
theorem suffix_1150 : blockSum 1150 851 = (-75430247616:ℤ) := by
  change blockSum 1150 (10+841) = _
  rw [blockSplit,block_1150]
  rw [show (1150+10:ℕ)=1160 by decide,suffix_1160]
  norm_num
theorem suffix_1140 : blockSum 1140 861 = (-160847106427:ℤ) := by
  change blockSum 1140 (10+851) = _
  rw [blockSplit,block_1140]
  rw [show (1140+10:ℕ)=1150 by decide,suffix_1150]
  norm_num
theorem suffix_1130 : blockSum 1130 871 = (-244275318084:ℤ) := by
  change blockSum 1130 (10+861) = _
  rw [blockSplit,block_1130]
  rw [show (1130+10:ℕ)=1140 by decide,suffix_1140]
  norm_num
theorem suffix_1120 : blockSum 1120 881 = (-209868370557:ℤ) := by
  change blockSum 1120 (10+871) = _
  rw [blockSplit,block_1120]
  rw [show (1120+10:ℕ)=1130 by decide,suffix_1130]
  norm_num
theorem suffix_1110 : blockSum 1110 891 = (-249067415539:ℤ) := by
  change blockSum 1110 (10+881) = _
  rw [blockSplit,block_1110]
  rw [show (1110+10:ℕ)=1120 by decide,suffix_1120]
  norm_num
theorem suffix_1100 : blockSum 1100 901 = (-23690534308:ℤ) := by
  change blockSum 1100 (10+891) = _
  rw [blockSplit,block_1100]
  rw [show (1100+10:ℕ)=1110 by decide,suffix_1110]
  norm_num
theorem suffix_1090 : blockSum 1090 911 = (2832034837:ℤ) := by
  change blockSum 1090 (10+901) = _
  rw [blockSplit,block_1090]
  rw [show (1090+10:ℕ)=1100 by decide,suffix_1100]
  norm_num
theorem suffix_1080 : blockSum 1080 921 = (-114019506550:ℤ) := by
  change blockSum 1080 (10+911) = _
  rw [blockSplit,block_1080]
  rw [show (1080+10:ℕ)=1090 by decide,suffix_1090]
  norm_num
theorem suffix_1070 : blockSum 1070 931 = (-101229598796:ℤ) := by
  change blockSum 1070 (10+921) = _
  rw [blockSplit,block_1070]
  rw [show (1070+10:ℕ)=1080 by decide,suffix_1080]
  norm_num
theorem suffix_1060 : blockSum 1060 941 = (23961067776:ℤ) := by
  change blockSum 1060 (10+931) = _
  rw [blockSplit,block_1060]
  rw [show (1060+10:ℕ)=1070 by decide,suffix_1070]
  norm_num
theorem suffix_1050 : blockSum 1050 951 = (-63791120377:ℤ) := by
  change blockSum 1050 (10+941) = _
  rw [blockSplit,block_1050]
  rw [show (1050+10:ℕ)=1060 by decide,suffix_1060]
  norm_num
theorem suffix_1040 : blockSum 1040 961 = (76341407339:ℤ) := by
  change blockSum 1040 (10+951) = _
  rw [blockSplit,block_1040]
  rw [show (1040+10:ℕ)=1050 by decide,suffix_1050]
  norm_num
theorem suffix_1030 : blockSum 1030 971 = (-231063986595:ℤ) := by
  change blockSum 1030 (10+961) = _
  rw [blockSplit,block_1030]
  rw [show (1030+10:ℕ)=1040 by decide,suffix_1040]
  norm_num
theorem suffix_1020 : blockSum 1020 981 = (320009182092:ℤ) := by
  change blockSum 1020 (10+971) = _
  rw [blockSplit,block_1020]
  rw [show (1020+10:ℕ)=1030 by decide,suffix_1030]
  norm_num
theorem suffix_1010 : blockSum 1010 991 = (656670993379:ℤ) := by
  change blockSum 1010 (10+981) = _
  rw [blockSplit,block_1010]
  rw [show (1010+10:ℕ)=1020 by decide,suffix_1020]
  norm_num
theorem suffix_1000 : blockSum 1000 1001 = (1877017763890:ℤ) := by
  change blockSum 1000 (10+991) = _
  rw [blockSplit,block_1000]
  rw [show (1000+10:ℕ)=1010 by decide,suffix_1010]
  norm_num
theorem suffix_990 : blockSum 990 1011 = (1501222856184:ℤ) := by
  change blockSum 990 (10+1001) = _
  rw [blockSplit,block_990]
  rw [show (990+10:ℕ)=1000 by decide,suffix_1000]
  norm_num
theorem suffix_980 : blockSum 980 1021 = (1063260540300:ℤ) := by
  change blockSum 980 (10+1011) = _
  rw [blockSplit,block_980]
  rw [show (980+10:ℕ)=990 by decide,suffix_990]
  norm_num
theorem suffix_970 : blockSum 970 1031 = (1067207071290:ℤ) := by
  change blockSum 970 (10+1021) = _
  rw [blockSplit,block_970]
  rw [show (970+10:ℕ)=980 by decide,suffix_980]
  norm_num
theorem suffix_960 : blockSum 960 1041 = (797116300504:ℤ) := by
  change blockSum 960 (10+1031) = _
  rw [blockSplit,block_960]
  rw [show (960+10:ℕ)=970 by decide,suffix_970]
  norm_num
theorem suffix_950 : blockSum 950 1051 = (1010044084432:ℤ) := by
  change blockSum 950 (10+1041) = _
  rw [blockSplit,block_950]
  rw [show (950+10:ℕ)=960 by decide,suffix_960]
  norm_num
theorem suffix_940 : blockSum 940 1061 = (694345003696:ℤ) := by
  change blockSum 940 (10+1051) = _
  rw [blockSplit,block_940]
  rw [show (940+10:ℕ)=950 by decide,suffix_950]
  norm_num
theorem suffix_930 : blockSum 930 1071 = (1050634292313:ℤ) := by
  change blockSum 930 (10+1061) = _
  rw [blockSplit,block_930]
  rw [show (930+10:ℕ)=940 by decide,suffix_940]
  norm_num
theorem suffix_920 : blockSum 920 1081 = (850961824687:ℤ) := by
  change blockSum 920 (10+1071) = _
  rw [blockSplit,block_920]
  rw [show (920+10:ℕ)=930 by decide,suffix_930]
  norm_num
theorem suffix_910 : blockSum 910 1091 = (595062593811:ℤ) := by
  change blockSum 910 (10+1081) = _
  rw [blockSplit,block_910]
  rw [show (910+10:ℕ)=920 by decide,suffix_920]
  norm_num
theorem suffix_900 : blockSum 900 1101 = (583721366225:ℤ) := by
  change blockSum 900 (10+1091) = _
  rw [blockSplit,block_900]
  rw [show (900+10:ℕ)=910 by decide,suffix_910]
  norm_num
theorem suffix_890 : blockSum 890 1111 = (784234863632:ℤ) := by
  change blockSum 890 (10+1101) = _
  rw [blockSplit,block_890]
  rw [show (890+10:ℕ)=900 by decide,suffix_900]
  norm_num
theorem suffix_880 : blockSum 880 1121 = (897575056108:ℤ) := by
  change blockSum 880 (10+1111) = _
  rw [blockSplit,block_880]
  rw [show (880+10:ℕ)=890 by decide,suffix_890]
  norm_num
theorem suffix_870 : blockSum 870 1131 = (976325267785:ℤ) := by
  change blockSum 870 (10+1121) = _
  rw [blockSplit,block_870]
  rw [show (870+10:ℕ)=880 by decide,suffix_880]
  norm_num
theorem suffix_860 : blockSum 860 1141 = (824448350677:ℤ) := by
  change blockSum 860 (10+1131) = _
  rw [blockSplit,block_860]
  rw [show (860+10:ℕ)=870 by decide,suffix_870]
  norm_num
theorem suffix_850 : blockSum 850 1151 = (859691131253:ℤ) := by
  change blockSum 850 (10+1141) = _
  rw [blockSplit,block_850]
  rw [show (850+10:ℕ)=860 by decide,suffix_860]
  norm_num
theorem suffix_840 : blockSum 840 1161 = (803798860731:ℤ) := by
  change blockSum 840 (10+1151) = _
  rw [blockSplit,block_840]
  rw [show (840+10:ℕ)=850 by decide,suffix_850]
  norm_num
theorem suffix_830 : blockSum 830 1171 = (836862317499:ℤ) := by
  change blockSum 830 (10+1161) = _
  rw [blockSplit,block_830]
  rw [show (830+10:ℕ)=840 by decide,suffix_840]
  norm_num
theorem suffix_820 : blockSum 820 1181 = (743199429985:ℤ) := by
  change blockSum 820 (10+1171) = _
  rw [blockSplit,block_820]
  rw [show (820+10:ℕ)=830 by decide,suffix_830]
  norm_num
theorem suffix_810 : blockSum 810 1191 = (794795113339:ℤ) := by
  change blockSum 810 (10+1181) = _
  rw [blockSplit,block_810]
  rw [show (810+10:ℕ)=820 by decide,suffix_820]
  norm_num
theorem suffix_800 : blockSum 800 1201 = (742138898311:ℤ) := by
  change blockSum 800 (10+1191) = _
  rw [blockSplit,block_800]
  rw [show (800+10:ℕ)=810 by decide,suffix_810]
  norm_num
theorem suffix_790 : blockSum 790 1211 = (653622522883:ℤ) := by
  change blockSum 790 (10+1201) = _
  rw [blockSplit,block_790]
  rw [show (790+10:ℕ)=800 by decide,suffix_800]
  norm_num
theorem suffix_780 : blockSum 780 1221 = (666758283278:ℤ) := by
  change blockSum 780 (10+1211) = _
  rw [blockSplit,block_780]
  rw [show (780+10:ℕ)=790 by decide,suffix_790]
  norm_num
theorem suffix_770 : blockSum 770 1231 = (679539761147:ℤ) := by
  change blockSum 770 (10+1221) = _
  rw [blockSplit,block_770]
  rw [show (770+10:ℕ)=780 by decide,suffix_780]
  norm_num
theorem suffix_760 : blockSum 760 1241 = (680831492581:ℤ) := by
  change blockSum 760 (10+1231) = _
  rw [blockSplit,block_760]
  rw [show (760+10:ℕ)=770 by decide,suffix_770]
  norm_num
theorem suffix_750 : blockSum 750 1251 = (740820022629:ℤ) := by
  change blockSum 750 (10+1241) = _
  rw [blockSplit,block_750]
  rw [show (750+10:ℕ)=760 by decide,suffix_760]
  norm_num
theorem suffix_740 : blockSum 740 1261 = (775979915206:ℤ) := by
  change blockSum 740 (10+1251) = _
  rw [blockSplit,block_740]
  rw [show (740+10:ℕ)=750 by decide,suffix_750]
  norm_num
theorem suffix_730 : blockSum 730 1271 = (699325762688:ℤ) := by
  change blockSum 730 (10+1261) = _
  rw [blockSplit,block_730]
  rw [show (730+10:ℕ)=740 by decide,suffix_740]
  norm_num
theorem suffix_720 : blockSum 720 1281 = (683703487098:ℤ) := by
  change blockSum 720 (10+1271) = _
  rw [blockSplit,block_720]
  rw [show (720+10:ℕ)=730 by decide,suffix_730]
  norm_num
theorem suffix_710 : blockSum 710 1291 = (680676705600:ℤ) := by
  change blockSum 710 (10+1281) = _
  rw [blockSplit,block_710]
  rw [show (710+10:ℕ)=720 by decide,suffix_720]
  norm_num
theorem suffix_700 : blockSum 700 1301 = (689874377279:ℤ) := by
  change blockSum 700 (10+1291) = _
  rw [blockSplit,block_700]
  rw [show (700+10:ℕ)=710 by decide,suffix_710]
  norm_num
theorem suffix_690 : blockSum 690 1311 = (660515932903:ℤ) := by
  change blockSum 690 (10+1301) = _
  rw [blockSplit,block_690]
  rw [show (690+10:ℕ)=700 by decide,suffix_700]
  norm_num
theorem suffix_680 : blockSum 680 1321 = (659971880290:ℤ) := by
  change blockSum 680 (10+1311) = _
  rw [blockSplit,block_680]
  rw [show (680+10:ℕ)=690 by decide,suffix_690]
  norm_num
theorem suffix_670 : blockSum 670 1331 = (653652304968:ℤ) := by
  change blockSum 670 (10+1321) = _
  rw [blockSplit,block_670]
  rw [show (670+10:ℕ)=680 by decide,suffix_680]
  norm_num
theorem suffix_660 : blockSum 660 1341 = (646753514230:ℤ) := by
  change blockSum 660 (10+1331) = _
  rw [blockSplit,block_660]
  rw [show (660+10:ℕ)=670 by decide,suffix_670]
  norm_num
theorem suffix_650 : blockSum 650 1351 = (655939646530:ℤ) := by
  change blockSum 650 (10+1341) = _
  rw [blockSplit,block_650]
  rw [show (650+10:ℕ)=660 by decide,suffix_660]
  norm_num
theorem suffix_640 : blockSum 640 1361 = (649160634900:ℤ) := by
  change blockSum 640 (10+1351) = _
  rw [blockSplit,block_640]
  rw [show (640+10:ℕ)=650 by decide,suffix_650]
  norm_num
theorem suffix_630 : blockSum 630 1371 = (657227200317:ℤ) := by
  change blockSum 630 (10+1361) = _
  rw [blockSplit,block_630]
  rw [show (630+10:ℕ)=640 by decide,suffix_640]
  norm_num
theorem suffix_620 : blockSum 620 1381 = (661456584153:ℤ) := by
  change blockSum 620 (10+1371) = _
  rw [blockSplit,block_620]
  rw [show (620+10:ℕ)=630 by decide,suffix_630]
  norm_num
theorem suffix_610 : blockSum 610 1391 = (658481707118:ℤ) := by
  change blockSum 610 (10+1381) = _
  rw [blockSplit,block_610]
  rw [show (610+10:ℕ)=620 by decide,suffix_620]
  norm_num
theorem suffix_600 : blockSum 600 1401 = (656831539503:ℤ) := by
  change blockSum 600 (10+1391) = _
  rw [blockSplit,block_600]
  rw [show (600+10:ℕ)=610 by decide,suffix_610]
  norm_num
theorem suffix_590 : blockSum 590 1411 = (658417111202:ℤ) := by
  change blockSum 590 (10+1401) = _
  rw [blockSplit,block_590]
  rw [show (590+10:ℕ)=600 by decide,suffix_600]
  norm_num
theorem suffix_580 : blockSum 580 1421 = (660330856848:ℤ) := by
  change blockSum 580 (10+1411) = _
  rw [blockSplit,block_580]
  rw [show (580+10:ℕ)=590 by decide,suffix_590]
  norm_num
theorem suffix_570 : blockSum 570 1431 = (655655631682:ℤ) := by
  change blockSum 570 (10+1421) = _
  rw [blockSplit,block_570]
  rw [show (570+10:ℕ)=580 by decide,suffix_580]
  norm_num
theorem suffix_560 : blockSum 560 1441 = (653634209628:ℤ) := by
  change blockSum 560 (10+1431) = _
  rw [blockSplit,block_560]
  rw [show (560+10:ℕ)=570 by decide,suffix_570]
  norm_num
theorem suffix_550 : blockSum 550 1451 = (650649919841:ℤ) := by
  change blockSum 550 (10+1441) = _
  rw [blockSplit,block_550]
  rw [show (550+10:ℕ)=560 by decide,suffix_560]
  norm_num
theorem suffix_540 : blockSum 540 1461 = (656235531040:ℤ) := by
  change blockSum 540 (10+1451) = _
  rw [blockSplit,block_540]
  rw [show (540+10:ℕ)=550 by decide,suffix_550]
  norm_num
theorem suffix_530 : blockSum 530 1471 = (655952007235:ℤ) := by
  change blockSum 530 (10+1461) = _
  rw [blockSplit,block_530]
  rw [show (530+10:ℕ)=540 by decide,suffix_540]
  norm_num
theorem suffix_520 : blockSum 520 1481 = (654467552661:ℤ) := by
  change blockSum 520 (10+1471) = _
  rw [blockSplit,block_520]
  rw [show (520+10:ℕ)=530 by decide,suffix_530]
  norm_num
theorem suffix_510 : blockSum 510 1491 = (651814678625:ℤ) := by
  change blockSum 510 (10+1481) = _
  rw [blockSplit,block_510]
  rw [show (510+10:ℕ)=520 by decide,suffix_520]
  norm_num
theorem suffix_500 : blockSum 500 1501 = (652510645358:ℤ) := by
  change blockSum 500 (10+1491) = _
  rw [blockSplit,block_500]
  rw [show (500+10:ℕ)=510 by decide,suffix_510]
  norm_num
theorem suffix_490 : blockSum 490 1511 = (650770595856:ℤ) := by
  change blockSum 490 (10+1501) = _
  rw [blockSplit,block_490]
  rw [show (490+10:ℕ)=500 by decide,suffix_500]
  norm_num
theorem suffix_480 : blockSum 480 1521 = (650793997095:ℤ) := by
  change blockSum 480 (10+1511) = _
  rw [blockSplit,block_480]
  rw [show (480+10:ℕ)=490 by decide,suffix_490]
  norm_num
theorem suffix_470 : blockSum 470 1531 = (652767574486:ℤ) := by
  change blockSum 470 (10+1521) = _
  rw [blockSplit,block_470]
  rw [show (470+10:ℕ)=480 by decide,suffix_480]
  norm_num
theorem suffix_460 : blockSum 460 1541 = (653216133353:ℤ) := by
  change blockSum 460 (10+1531) = _
  rw [blockSplit,block_460]
  rw [show (460+10:ℕ)=470 by decide,suffix_470]
  norm_num
theorem suffix_450 : blockSum 450 1551 = (653590831822:ℤ) := by
  change blockSum 450 (10+1541) = _
  rw [blockSplit,block_450]
  rw [show (450+10:ℕ)=460 by decide,suffix_460]
  norm_num
theorem suffix_440 : blockSum 440 1561 = (653771584389:ℤ) := by
  change blockSum 440 (10+1551) = _
  rw [blockSplit,block_440]
  rw [show (440+10:ℕ)=450 by decide,suffix_450]
  norm_num
theorem suffix_430 : blockSum 430 1571 = (654392097071:ℤ) := by
  change blockSum 430 (10+1561) = _
  rw [blockSplit,block_430]
  rw [show (430+10:ℕ)=440 by decide,suffix_440]
  norm_num
theorem suffix_420 : blockSum 420 1581 = (654672124088:ℤ) := by
  change blockSum 420 (10+1571) = _
  rw [blockSplit,block_420]
  rw [show (420+10:ℕ)=430 by decide,suffix_430]
  norm_num
theorem suffix_410 : blockSum 410 1591 = (654513511806:ℤ) := by
  change blockSum 410 (10+1581) = _
  rw [blockSplit,block_410]
  rw [show (410+10:ℕ)=420 by decide,suffix_420]
  norm_num
theorem suffix_400 : blockSum 400 1601 = (654573612122:ℤ) := by
  change blockSum 400 (10+1591) = _
  rw [blockSplit,block_400]
  rw [show (400+10:ℕ)=410 by decide,suffix_410]
  norm_num
theorem suffix_390 : blockSum 390 1611 = (654816608609:ℤ) := by
  change blockSum 390 (10+1601) = _
  rw [blockSplit,block_390]
  rw [show (390+10:ℕ)=400 by decide,suffix_400]
  norm_num
theorem suffix_380 : blockSum 380 1621 = (654633892673:ℤ) := by
  change blockSum 380 (10+1611) = _
  rw [blockSplit,block_380]
  rw [show (380+10:ℕ)=390 by decide,suffix_390]
  norm_num
theorem suffix_370 : blockSum 370 1631 = (654424767516:ℤ) := by
  change blockSum 370 (10+1621) = _
  rw [blockSplit,block_370]
  rw [show (370+10:ℕ)=380 by decide,suffix_380]
  norm_num
theorem suffix_360 : blockSum 360 1641 = (654438447082:ℤ) := by
  change blockSum 360 (10+1631) = _
  rw [blockSplit,block_360]
  rw [show (360+10:ℕ)=370 by decide,suffix_370]
  norm_num
theorem suffix_350 : blockSum 350 1651 = (654339880936:ℤ) := by
  change blockSum 350 (10+1641) = _
  rw [blockSplit,block_350]
  rw [show (350+10:ℕ)=360 by decide,suffix_360]
  norm_num
theorem suffix_340 : blockSum 340 1661 = (654381188663:ℤ) := by
  change blockSum 340 (10+1651) = _
  rw [blockSplit,block_340]
  rw [show (340+10:ℕ)=350 by decide,suffix_350]
  norm_num
theorem suffix_330 : blockSum 330 1671 = (654352186196:ℤ) := by
  change blockSum 330 (10+1661) = _
  rw [blockSplit,block_330]
  rw [show (330+10:ℕ)=340 by decide,suffix_340]
  norm_num
theorem suffix_320 : blockSum 320 1681 = (654263251292:ℤ) := by
  change blockSum 320 (10+1671) = _
  rw [blockSplit,block_320]
  rw [show (320+10:ℕ)=330 by decide,suffix_330]
  norm_num
theorem suffix_310 : blockSum 310 1691 = (654280134143:ℤ) := by
  change blockSum 310 (10+1681) = _
  rw [blockSplit,block_310]
  rw [show (310+10:ℕ)=320 by decide,suffix_320]
  norm_num
theorem suffix_300 : blockSum 300 1701 = (654276775974:ℤ) := by
  change blockSum 300 (10+1691) = _
  rw [blockSplit,block_300]
  rw [show (300+10:ℕ)=310 by decide,suffix_310]
  norm_num
theorem suffix_290 : blockSum 290 1711 = (654324910826:ℤ) := by
  change blockSum 290 (10+1701) = _
  rw [blockSplit,block_290]
  rw [show (290+10:ℕ)=300 by decide,suffix_300]
  norm_num
theorem suffix_280 : blockSum 280 1721 = (654340968003:ℤ) := by
  change blockSum 280 (10+1711) = _
  rw [blockSplit,block_280]
  rw [show (280+10:ℕ)=290 by decide,suffix_290]
  norm_num
theorem suffix_270 : blockSum 270 1731 = (654304779822:ℤ) := by
  change blockSum 270 (10+1721) = _
  rw [blockSplit,block_270]
  rw [show (270+10:ℕ)=280 by decide,suffix_280]
  norm_num
theorem suffix_260 : blockSum 260 1741 = (654276994630:ℤ) := by
  change blockSum 260 (10+1731) = _
  rw [blockSplit,block_260]
  rw [show (260+10:ℕ)=270 by decide,suffix_270]
  norm_num
theorem suffix_250 : blockSum 250 1751 = (654268751423:ℤ) := by
  change blockSum 250 (10+1741) = _
  rw [blockSplit,block_250]
  rw [show (250+10:ℕ)=260 by decide,suffix_260]
  norm_num
theorem suffix_240 : blockSum 240 1761 = (654264867858:ℤ) := by
  change blockSum 240 (10+1751) = _
  rw [blockSplit,block_240]
  rw [show (240+10:ℕ)=250 by decide,suffix_250]
  norm_num
theorem suffix_230 : blockSum 230 1771 = (654268375942:ℤ) := by
  change blockSum 230 (10+1761) = _
  rw [blockSplit,block_230]
  rw [show (230+10:ℕ)=240 by decide,suffix_240]
  norm_num
theorem suffix_220 : blockSum 220 1781 = (654267285607:ℤ) := by
  change blockSum 220 (10+1771) = _
  rw [blockSplit,block_220]
  rw [show (220+10:ℕ)=230 by decide,suffix_230]
  norm_num
theorem suffix_210 : blockSum 210 1791 = (654259334364:ℤ) := by
  change blockSum 210 (10+1781) = _
  rw [blockSplit,block_210]
  rw [show (210+10:ℕ)=220 by decide,suffix_220]
  norm_num
theorem suffix_200 : blockSum 200 1801 = (654250214009:ℤ) := by
  change blockSum 200 (10+1791) = _
  rw [blockSplit,block_200]
  rw [show (200+10:ℕ)=210 by decide,suffix_210]
  norm_num
theorem suffix_190 : blockSum 190 1811 = (654253492264:ℤ) := by
  change blockSum 190 (10+1801) = _
  rw [blockSplit,block_190]
  rw [show (190+10:ℕ)=200 by decide,suffix_200]
  norm_num
theorem suffix_180 : blockSum 180 1821 = (654252158012:ℤ) := by
  change blockSum 180 (10+1811) = _
  rw [blockSplit,block_180]
  rw [show (180+10:ℕ)=190 by decide,suffix_190]
  norm_num
theorem suffix_170 : blockSum 170 1831 = (654249789055:ℤ) := by
  change blockSum 170 (10+1821) = _
  rw [blockSplit,block_170]
  rw [show (170+10:ℕ)=180 by decide,suffix_180]
  norm_num
theorem suffix_160 : blockSum 160 1841 = (654247886449:ℤ) := by
  change blockSum 160 (10+1831) = _
  rw [blockSplit,block_160]
  rw [show (160+10:ℕ)=170 by decide,suffix_170]
  norm_num
theorem suffix_150 : blockSum 150 1851 = (654248498068:ℤ) := by
  change blockSum 150 (10+1841) = _
  rw [blockSplit,block_150]
  rw [show (150+10:ℕ)=160 by decide,suffix_160]
  norm_num
theorem suffix_140 : blockSum 140 1861 = (654249618450:ℤ) := by
  change blockSum 140 (10+1851) = _
  rw [blockSplit,block_140]
  rw [show (140+10:ℕ)=150 by decide,suffix_150]
  norm_num
theorem suffix_130 : blockSum 130 1871 = (654248528877:ℤ) := by
  change blockSum 130 (10+1861) = _
  rw [blockSplit,block_130]
  rw [show (130+10:ℕ)=140 by decide,suffix_140]
  norm_num
theorem suffix_120 : blockSum 120 1881 = (654248233567:ℤ) := by
  change blockSum 120 (10+1871) = _
  rw [blockSplit,block_120]
  rw [show (120+10:ℕ)=130 by decide,suffix_130]
  norm_num
theorem suffix_110 : blockSum 110 1891 = (654248609604:ℤ) := by
  change blockSum 110 (10+1881) = _
  rw [blockSplit,block_110]
  rw [show (110+10:ℕ)=120 by decide,suffix_120]
  norm_num
theorem suffix_100 : blockSum 100 1901 = (654248726569:ℤ) := by
  change blockSum 100 (10+1891) = _
  rw [blockSplit,block_100]
  rw [show (100+10:ℕ)=110 by decide,suffix_110]
  norm_num
theorem suffix_90 : blockSum 90 1911 = (654248271632:ℤ) := by
  change blockSum 90 (10+1901) = _
  rw [blockSplit,block_90]
  rw [show (90+10:ℕ)=100 by decide,suffix_100]
  norm_num
theorem suffix_80 : blockSum 80 1921 = (654248123444:ℤ) := by
  change blockSum 80 (10+1911) = _
  rw [blockSplit,block_80]
  rw [show (80+10:ℕ)=90 by decide,suffix_90]
  norm_num
theorem suffix_70 : blockSum 70 1931 = (654247724462:ℤ) := by
  change blockSum 70 (10+1921) = _
  rw [blockSplit,block_70]
  rw [show (70+10:ℕ)=80 by decide,suffix_80]
  norm_num
theorem suffix_60 : blockSum 60 1941 = (654247570308:ℤ) := by
  change blockSum 60 (10+1931) = _
  rw [blockSplit,block_60]
  rw [show (60+10:ℕ)=70 by decide,suffix_70]
  norm_num
theorem suffix_50 : blockSum 50 1951 = (654247554802:ℤ) := by
  change blockSum 50 (10+1941) = _
  rw [blockSplit,block_50]
  rw [show (50+10:ℕ)=60 by decide,suffix_60]
  norm_num
theorem suffix_40 : blockSum 40 1961 = (654247471837:ℤ) := by
  change blockSum 40 (10+1951) = _
  rw [blockSplit,block_40]
  rw [show (40+10:ℕ)=50 by decide,suffix_50]
  norm_num
theorem suffix_30 : blockSum 30 1971 = (654247468198:ℤ) := by
  change blockSum 30 (10+1961) = _
  rw [blockSplit,block_30]
  rw [show (30+10:ℕ)=40 by decide,suffix_40]
  norm_num
theorem suffix_20 : blockSum 20 1981 = (654247469466:ℤ) := by
  change blockSum 20 (10+1971) = _
  rw [blockSplit,block_20]
  rw [show (20+10:ℕ)=30 by decide,suffix_30]
  norm_num
theorem suffix_10 : blockSum 10 1991 = (654247422166:ℤ) := by
  change blockSum 10 (10+1981) = _
  rw [blockSplit,block_10]
  rw [show (10+10:ℕ)=20 by decide,suffix_20]
  norm_num
theorem suffix_0 : blockSum 0 2001 = (654247446190:ℤ) := by
  change blockSum 0 (10+1991) = _
  rw [blockSplit,block_0]
  rw [show (0+10:ℕ)=10 by decide,suffix_10]
  norm_num
#print axioms suffix_0
end CrossCloseLattice
