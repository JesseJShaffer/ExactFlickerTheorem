module

public import RiemannHypothesis.Research.Chi12P36BandCertEngine
import all RiemannHypothesis.Research.Chi12Row0Deg9To12JensenTheorem

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.PrefixGoal
open MeasureTheory
open ExactFlickerTheorem.RiemannHypothesis.Research
open HigherDegJensenHyperbolicityBridge Chi12LogDerivAndBLEnvelope
open FixedPoint36SimpsonEngine FixedPoint12SimpsonEngine Chi4P36NodeAndM4Engine
open Chi4P36BandCertEngine Chi12P36WindowNodeAndM4Engine Chi12P36BandCertEngine
open Chi12Row0Deg9To12JensenTheorem

@[expose] public section

-- 900 Simpson panels on [0, 27/10]. Each leaf certifies the two directed sums.

abbrev chi12Samples13 := chi12BandPacked36Win 13 1 0 1500000000000000000000000000000000 1 1 1000000000000000000000000000000000000 1000000000000000000000000000000004095 1000000000000000000000000000000000000 1000000000000000000000000000000004095 1000750281320325685571536281370193823 1000750281320325685571536281370193836
private theorem panel_L00 : simpRangeVecSum 900 chi12Samples13 4 0 14 = [0, 160] := rfl
private theorem panel_L01 : simpRangeVecSum 900 chi12Samples13 4 14 14 = [0, 168] := rfl
private theorem panel_L02 : simpRangeVecSum 900 chi12Samples13 4 28 14 = [682310, 682486] := rfl
private theorem panel_L03 : simpRangeVecSum 900 chi12Samples13 4 42 14 = [1717022558, 1717022730] := rfl
private theorem panel_L04 : simpRangeVecSum 900 chi12Samples13 4 56 14 = [734005990502, 734005990670] := rfl
private theorem panel_L05 : simpRangeVecSum 900 chi12Samples13 4 70 14 = [102501060966394, 102501060966562] := rfl
private theorem panel_L06 : simpRangeVecSum 900 chi12Samples13 4 84 14 = [6614437567548542, 6614437567548710] := rfl
private theorem panel_L07 : simpRangeVecSum 900 chi12Samples13 4 98 14 = [242536930041091202, 242536930041091374] := rfl
private theorem panel_L08 : simpRangeVecSum 900 chi12Samples13 4 112 14 = [5774676567211805870, 5774676567211806038] := rfl
private theorem panel_L09 : simpRangeVecSum 900 chi12Samples13 4 126 14 = [97802750111071883854, 97802750111071884022] := rfl
private theorem panel_L10 : simpRangeVecSum 900 chi12Samples13 4 140 14 = [1257556359523071546896, 1257556359523071547064] := rfl
private theorem panel_L11 : simpRangeVecSum 900 chi12Samples13 4 154 14 = [12880988470065816438592, 12880988470065816438770] := rfl
private theorem panel_L12 : simpRangeVecSum 900 chi12Samples13 4 168 14 = [109014315497557798874844, 109014315497557798875160] := rfl
private theorem panel_L13 : simpRangeVecSum 900 chi12Samples13 4 182 14 = [784259662243769264908442, 784259662243769264909758] := rfl
private theorem panel_L14 : simpRangeVecSum 900 chi12Samples13 4 196 14 = [4905065717041275728065036, 4905065717041275728072738] := rfl
private theorem panel_L15 : simpRangeVecSum 900 chi12Samples13 4 210 15 = [29901389286498322435121938, 29901389286498322435170174] := rfl
private theorem panel_L16 : simpRangeVecSum 900 chi12Samples13 4 225 14 = [145474112372060202112632030, 145474112372060202112876144] := rfl
private theorem panel_L17 : simpRangeVecSum 900 chi12Samples13 4 239 14 = [655400103397723087364583798, 655400103397723087365729874] := rfl
private theorem panel_L18 : simpRangeVecSum 900 chi12Samples13 4 253 14 = [2714405206747749997116846316, 2714405206747749997121794658] := rfl
private theorem panel_L19 : simpRangeVecSum 900 chi12Samples13 4 267 14 = [10423463392859300240670066134, 10423463392859300240689877808] := rfl
private theorem panel_L20 : simpRangeVecSum 900 chi12Samples13 4 281 14 = [37384333745981125977006483232, 37384333745981125977080570282] := rfl
private theorem panel_L21 : simpRangeVecSum 900 chi12Samples13 4 295 14 = [126017316555347641174138130062, 126017316555347641174398527894] := rfl
private theorem panel_L22 : simpRangeVecSum 900 chi12Samples13 4 309 14 = [401409783357444212332422812062, 401409783357444212333287695272] := rfl
private theorem panel_L23 : simpRangeVecSum 900 chi12Samples13 4 323 14 = [1213978887242645770713521665300, 1213978887242645770716249069346] := rfl
private theorem panel_L24 : simpRangeVecSum 900 chi12Samples13 4 337 14 = [3500194274895409940465931897908, 3500194274895409940474131727450] := rfl
private theorem panel_L25 : simpRangeVecSum 900 chi12Samples13 4 351 14 = [9656229134814391390526403329526, 9656229134814391390549991776122] := rfl
private theorem panel_L26 : simpRangeVecSum 900 chi12Samples13 4 365 14 = [25571172066894546902429209065388, 25571172066894546902494345761424] := rfl
private theorem panel_L27 : simpRangeVecSum 900 chi12Samples13 4 379 14 = [65186538445631889652525400933088, 65186538445631889652698549962854] := rfl
private theorem panel_L28 : simpRangeVecSum 900 chi12Samples13 4 393 14 = [160372967806867552630821423103444, 160372967806867552631265628370578] := rfl
private theorem panel_L29 : simpRangeVecSum 900 chi12Samples13 4 407 14 = [381641407879983492629212520321896, 381641407879983492630314824428710] := rfl
private theorem panel_L30 : simpRangeVecSum 900 chi12Samples13 4 421 14 = [880267252355369989375386464987792, 880267252355369989378037751045552] := rfl
private theorem panel_L31 : simpRangeVecSum 900 chi12Samples13 4 435 15 = [2253288863735155842985631783131034, 2253288863735155842992726975849418] := rfl
private theorem panel_L32 : simpRangeVecSum 900 chi12Samples13 4 450 14 = [4618873635151070948594759114816412, 4618873635151070948609947467646748] := rfl
private theorem panel_L33 : simpRangeVecSum 900 chi12Samples13 4 464 14 = [9777141239176518096174679511614300, 9777141239176518096208206108638578] := rfl
private theorem panel_L34 : simpRangeVecSum 900 chi12Samples13 4 478 14 = [20189372366001281394007110510858084, 20189372366001281394079305192771874] := rfl
private theorem panel_L35 : simpRangeVecSum 900 chi12Samples13 4 492 14 = [40718986022707392315305322953424052, 40718986022707392315457162815591682] := rfl
private theorem panel_L36 : simpRangeVecSum 900 chi12Samples13 4 506 14 = [80299780887598261915046409302703734, 80299780887598261915358665575132334] := rfl
private theorem panel_L37 : simpRangeVecSum 900 chi12Samples13 4 520 14 = [154992963390549276405678727132068002, 154992963390549276406307245730554524] := rfl
private theorem panel_L38 : simpRangeVecSum 900 chi12Samples13 4 534 14 = [293081168200455117030705995913646122, 293081168200455117031945376425955246] := rfl
private theorem panel_L39 : simpRangeVecSum 900 chi12Samples13 4 548 14 = [543381823853900647257265726374631344, 543381823853900647259661984520442484] := rfl
private theorem panel_L40 : simpRangeVecSum 900 chi12Samples13 4 562 14 = [988540819289487180863000504365832888, 988540819289487180867546572046742378] := rfl
private theorem panel_L41 : simpRangeVecSum 900 chi12Samples13 4 576 14 = [1765868623507867810306725068977179980, 1765868623507867810315193704328884866] := rfl
private theorem panel_L42 : simpRangeVecSum 900 chi12Samples13 4 590 14 = [3099358768948729171764824923169379044, 3099358768948729171780325273797061624] := rfl
private theorem panel_L43 : simpRangeVecSum 900 chi12Samples13 4 604 14 = [5347933468156004675056471269941488732, 5347933468156004675084362719914585208] := rfl
private theorem panel_L44 : simpRangeVecSum 900 chi12Samples13 4 618 14 = [9076728952574868644522527112735071340, 9076728952574868644571893416946490768] := rfl
private theorem panel_L45 : simpRangeVecSum 900 chi12Samples13 4 632 14 = [15160368273976022346083434605702952676, 15160368273976022346169420618602266496] := rfl
private theorem panel_L46 : simpRangeVecSum 900 chi12Samples13 4 646 14 = [24929621536582249942400327404552058594, 24929621536582249942547779570403902666] := rfl
private theorem panel_L47 : simpRangeVecSum 900 chi12Samples13 4 660 15 = [42815249528587439175812660838072505510, 42815249528587439176077059154265637982] := rfl
private theorem panel_L48 : simpRangeVecSum 900 chi12Samples13 4 675 14 = [65853091569799285531818958263850796286, 65853091569799285532243397662126046892] := rfl
private theorem panel_L49 : simpRangeVecSum 900 chi12Samples13 4 689 14 = [103494954903323145025375603865290230612, 103494954903323145026071232719266032442] := rfl
private theorem panel_L50 : simpRangeVecSum 900 chi12Samples13 4 703 14 = [160353854904714341777603330407270377106, 160353854904714341778727306528818492056] := rfl
private theorem panel_L51 : simpRangeVecSum 900 chi12Samples13 4 717 14 = [244999781298671057622725329357513385870, 244999781298671057624516194934108438096] := rfl
private theorem panel_L52 : simpRangeVecSum 900 chi12Samples13 4 731 14 = [369210232877202424160872570638694650172, 369210232877202424163687003738276799082] := rfl
private theorem panel_L53 : simpRangeVecSum 900 chi12Samples13 4 745 14 = [548891665596042641418308459819148922370, 548891665596042641422671849503764243480] := rfl
private theorem panel_L54 : simpRangeVecSum 900 chi12Samples13 4 759 14 = [805147734462644208634352230571429999072, 805147734462644208641026954664269125138] := rfl
private theorem panel_L55 : simpRangeVecSum 900 chi12Samples13 4 773 14 = [1165467640676941030625114656000420607534, 1165467640676941030635190432351422679258] := rfl
private theorem panel_L56 : simpRangeVecSum 900 chi12Samples13 4 787 14 = [1664980664248846214462946867295948698544, 1664980664248846214477957817691866422934] := rfl
private theorem panel_L57 : simpRangeVecSum 900 chi12Samples13 4 801 14 = [2347688373246171795760158511595776019366, 2347688373246171795782231454770094415204] := rfl
private theorem panel_L58 : simpRangeVecSum 900 chi12Samples13 4 815 14 = [3267545061322175229904126040164686448448, 3267545061322175229936163808120726632132] := rfl
private theorem panel_L59 : simpRangeVecSum 900 chi12Samples13 4 829 14 = [4489212183243782980039588587958116140066, 4489212183243782980085490598072847600206] := rfl
private theorem panel_L60 : simpRangeVecSum 900 chi12Samples13 4 843 14 = [6088268310162510669607353561188113299526, 6088268310162510669672273225033206302140] := rfl
private theorem panel_L61 : simpRangeVecSum 900 chi12Samples13 4 857 14 = [8150618880571081640307067143215164589570, 8150618880571081640397701726338379475800] := rfl
private theorem panel_L62 : simpRangeVecSum 900 chi12Samples13 4 871 14 = [10770828297405589892445671096812633376158, 10770828297405589892570574212322235034862] := rfl
private theorem panel_L63 : simpRangeVecSum 900 chi12Samples13 4 885 15 = [15584917469981203093064530966623318251160, 15584917469981203093253417718402258931926] := rfl
private theorem panel_L64 : simpRangeVecSum 900 chi12Samples13 4 900 14 = [18514385265086133515918786375741617538404, 18514385265086133516153214672569607062328] := rfl
private theorem panel_L65 : simpRangeVecSum 900 chi12Samples13 4 914 14 = [23493252535523675676056551563756711228270, 23493252535523675676366767640560927746504] := rfl
private theorem panel_L66 : simpRangeVecSum 900 chi12Samples13 4 928 14 = [29416767813396525657352260222889340152618, 29416767813396525657757336053691517247104] := rfl
private theorem panel_L67 : simpRangeVecSum 900 chi12Samples13 4 942 14 = [36341777747583549744799024953784951603132, 36341777747583549745320901219243942033076] := rfl
private theorem panel_L68 : simpRangeVecSum 900 chi12Samples13 4 956 14 = [44290342001770159229559048781719659910622, 44290342001770159230222318474377684831868] := rfl
private theorem panel_L69 : simpRangeVecSum 900 chi12Samples13 4 970 14 = [53238587397482203419082732771530343690166, 53238587397482203419914165459071787937648] := rfl
private theorem panel_L70 : simpRangeVecSum 900 chi12Samples13 4 984 14 = [63106234603663263777412011579927114960416, 63106234603663263778439772188076157459354] := rfl
private theorem panel_L71 : simpRangeVecSum 900 chi12Samples13 4 998 14 = [73748034810104865605084884785206726247922, 73748034810104865606337417063516061532844] := rfl
private theorem panel_L72 : simpRangeVecSum 900 chi12Samples13 4 1012 14 = [84948496186775381507862539378396098817728, 84948496186775381509367109923216264081222] := rfl
private theorem panel_L73 : simpRangeVecSum 900 chi12Samples13 4 1026 14 = [96421281971367286747281804907192382536772, 96421281971367286749062738494851121949094] := rfl
private theorem panel_L74 : simpRangeVecSum 900 chi12Samples13 4 1040 14 = [107814479996550397859568058118633770528184, 107814479996550397861644737360334869944182] := rfl
private theorem panel_L75 : simpRangeVecSum 900 chi12Samples13 4 1054 14 = [118722550380783932901481523401483567568330, 118722550380783932903866271769615432858624] := rfl
private theorem panel_L76 : simpRangeVecSum 900 chi12Samples13 4 1068 14 = [128705154206770256311066566636823730262050, 128705154206770256313762578304438901056652] := rfl
private theorem panel_L77 : simpRangeVecSum 900 chi12Samples13 4 1082 14 = [137312287290761128261236937900881189370470, 137312287290761128264236453672450771792328] := rfl
private theorem panel_L78 : simpRangeVecSum 900 chi12Samples13 4 1096 14 = [144114265345713064396686755344675922976894, 144114265345713064399969703602615382271044] := rfl
private theorem panel_L79 : simpRangeVecSum 900 chi12Samples13 4 1110 15 = [155890844725403834063592309869497889748570, 155890844725403834067299394451338461200644] := rfl
private theorem panel_L80 : simpRangeVecSum 900 chi12Samples13 4 1125 14 = [150917147608112120577939846175096573801516, 150917147608112120581686051978275898158148] := rfl
private theorem panel_L81 : simpRangeVecSum 900 chi12Samples13 4 1139 14 = [150281513768172185614750048222301362498414, 150281513768172185618640247442512016011568] := rfl
private theorem panel_L82 : simpRangeVecSum 900 chi12Samples13 4 1153 14 = [146948798197347644864617503274702148864012, 146948798197347644868584344265251020706174] := rfl
private theorem panel_L83 : simpRangeVecSum 900 chi12Samples13 4 1167 14 = [141024414035440621388085660735435095896254, 141024414035440621392055607851610238014734] := rfl
private theorem panel_L84 : simpRangeVecSum 900 chi12Samples13 4 1181 14 = [132755292625424559882326229881971448377018, 132755292625424559886223433288429041756908] := rfl
private theorem panel_L85 : simpRangeVecSum 900 chi12Samples13 4 1195 14 = [122514343490715843533677946730405082619264, 122514343490715843537428523675549373527080] := rfl
private theorem panel_L86 : simpRangeVecSum 900 chi12Samples13 4 1209 14 = [110773074564866834503280197985915525594058, 110773074564866834506816540489639334176252] := rfl
private theorem panel_L87 : simpRangeVecSum 900 chi12Samples13 4 1223 14 = [98065032610562640855123123445663437111094, 98065032610562640858387815807566652536634] := rfl
private theorem panel_L88 : simpRangeVecSum 900 chi12Samples13 4 1237 14 = [84944008269660857889594711598433901036130, 84944008269660857892543664038454447989190] := rfl
private theorem panel_L89 : simpRangeVecSum 900 chi12Samples13 4 1251 14 = [71941704512599179720350600316295018811020, 71941704512599179722955083629413198974728] := rfl
private theorem panel_L90 : simpRangeVecSum 900 chi12Samples13 4 1265 14 = [59529636420520402233446597458340271992500, 59529636420520402235693989179925426796260] := rfl
private theorem panel_L91 : simpRangeVecSum 900 chi12Samples13 4 1279 14 = [48089379654239509671779448621134220463476, 48089379654239509673672656097626410631074] := rfl
private theorem panel_L92 : simpRangeVecSum 900 chi12Samples13 4 1293 14 = [37894015979948931299686960766681675613590, 37894015979948931301242646619085140423406] := rfl
private theorem panel_L93 : simpRangeVecSum 900 chi12Samples13 4 1307 14 = [29101959300000110118391998594295436979896, 29101959300000110119637873432108852972948] := rfl
private theorem panel_L94 : simpRangeVecSum 900 chi12Samples13 4 1321 14 = [21762584418150376465639423320117085133442, 21762584418150376466610966702920609279654] := rfl
private theorem panel_L95 : simpRangeVecSum 900 chi12Samples13 4 1335 15 = [17078264189996887184318366201733886516368, 17078264189996887185114829264760551691608] := rfl
private theorem panel_L96 : simpRangeVecSum 900 chi12Samples13 4 1350 14 = [10812409550190823998973456195229413697352, 10812409550190823999500445528906624015382] := rfl
private theorem panel_L97 : simpRangeVecSum 900 chi12Samples13 4 1364 14 = [7399783852300058700661326326704206771060, 7399783852300058701037417604359395301382] := rfl
private theorem panel_L98 : simpRangeVecSum 900 chi12Samples13 4 1378 14 = [4910623984771785162680397432174116613672, 4910623984771785162940655477537435358362] := rfl
private theorem panel_L99 : simpRangeVecSum 900 chi12Samples13 4 1392 14 = [3156299788216832347530842796048098425844, 3156299788216832347705279264126249918162] := rfl
private theorem panel_L100 : simpRangeVecSum 900 chi12Samples13 4 1406 14 = [1962563469104810673106517244536043791370, 1962563469104810673219619830871571304082] := rfl
private theorem panel_L101 : simpRangeVecSum 900 chi12Samples13 4 1420 14 = [1179042093235399075833861399946322149106, 1179042093235399075904715679368473901332] := rfl
private theorem panel_L102 : simpRangeVecSum 900 chi12Samples13 4 1434 14 = [683481228573086393233643497056239721018, 683481228573086393276473628954807848860] := rfl
private theorem panel_L103 : simpRangeVecSum 900 chi12Samples13 4 1448 14 = [381787253271729792169555268865737374750, 381787253271729792194502843002790822858] := rfl
private theorem panel_L104 : simpRangeVecSum 900 chi12Samples13 4 1462 14 = [205207378712719015625108046803035653240, 205207378712719015639090453420029041842] := rfl
private theorem panel_L105 : simpRangeVecSum 900 chi12Samples13 4 1476 14 = [105972362635832062222189151509078846412, 105972362635832062229718572569913222230] := rfl
private theorem panel_L106 : simpRangeVecSum 900 chi12Samples13 4 1490 14 = [52498008941716630419050509488128919678, 52498008941716630422939974403811496432] := rfl
private theorem panel_L107 : simpRangeVecSum 900 chi12Samples13 4 1504 14 = [24907837187951602353752748013388439308, 24907837187951602355676989196945883978] := rfl
private theorem panel_L108 : simpRangeVecSum 900 chi12Samples13 4 1518 14 = [11298824787789183865636064359187923186, 11298824787789183866546255599365718466] := rfl
private theorem panel_L109 : simpRangeVecSum 900 chi12Samples13 4 1532 14 = [4891737291254948853701662932083155120, 4891737291254948854112568127347804610] := rfl
private theorem panel_L110 : simpRangeVecSum 900 chi12Samples13 4 1546 14 = [2017530890800215057988561798140155364, 2017530890800215058165284476183269130] := rfl
private theorem panel_L111 : simpRangeVecSum 900 chi12Samples13 4 1560 15 = [812907534873556967935038197874211536, 812907534873556968009350892273969924] := rfl
private theorem panel_L112 : simpRangeVecSum 900 chi12Samples13 4 1575 14 = [280468473459103517507980076179735918, 280468473459103517534767106022355606] := rfl
private theorem panel_L113 : simpRangeVecSum 900 chi12Samples13 4 1589 14 = [98554671127562941583557533595440758, 98554671127562941593395218561229210] := rfl
private theorem panel_L114 : simpRangeVecSum 900 chi12Samples13 4 1603 14 = [32716114575780438678837622805143048, 32716114575780438682273882877606016] := rfl
private theorem panel_L115 : simpRangeVecSum 900 chi12Samples13 4 1617 14 = [10236195533315654548447813768963834, 10236195533315654549607660920760412] := rfl
private theorem panel_L116 : simpRangeVecSum 900 chi12Samples13 4 1631 14 = [3011379544547842377061357180262152, 3011379544547842377468366657208482] := rfl
private theorem panel_L117 : simpRangeVecSum 900 chi12Samples13 4 1645 14 = [830912212666193351152925100638910, 830912212666193351335389707128500] := rfl
private theorem panel_L118 : simpRangeVecSum 900 chi12Samples13 4 1659 14 = [214473292826343568901801630622756, 214473292826343569031256586835930] := rfl
private theorem panel_L119 : simpRangeVecSum 900 chi12Samples13 4 1673 15 = [53647308419839567597048692391570, 53647308419839567748660886985324] := rfl
private theorem panel_L120 : simpRangeVecSum 900 chi12Samples13 4 1688 14 = [9994515178711063464731002720586, 9994515178711063635672580908200] := rfl
private theorem panel_L121 : simpRangeVecSum 900 chi12Samples13 4 1702 14 = [2061488860849425435487796521604, 2061488860849425648586901750834] := rfl
private theorem panel_L122 : simpRangeVecSum 900 chi12Samples13 4 1716 14 = [393052968380178027617734644056, 393052968380178293961867672202] := rfl
private theorem panel_L123 : simpRangeVecSum 900 chi12Samples13 4 1730 14 = [69050407899809040573637131282, 69050407899809372545723364760] := rfl
private theorem panel_L124 : simpRangeVecSum 900 chi12Samples13 4 1744 14 = [11139365075833068438169115244, 11139365075833478808259059260] := rfl
private theorem panel_L125 : simpRangeVecSum 900 chi12Samples13 4 1758 14 = [1644389593445949507632815920, 1644389593446463746077166050] := rfl
private theorem panel_L126 : simpRangeVecSum 900 chi12Samples13 4 1772 14 = [221311826300452932757137318, 221311826301087453389504140] := rfl
private theorem panel_L127 : simpRangeVecSum 900 chi12Samples13 4 1786 15 = [27221830495803304780661947, 27221830496605676209999375] := rfl
theorem chi12Simpson13Sum : simpRangeVecSum 900 chi12Samples13 11 0 1801 = [2826525748538369330099744207189852736202183, 2826525748538369330171940293668768659109291] :=
  ((simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl panel_L00 panel_L01) (simpRangeVecSum_pair rfl rfl panel_L02 panel_L03)) (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl panel_L04 panel_L05) (simpRangeVecSum_pair rfl rfl panel_L06 panel_L07))) (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl panel_L08 panel_L09) (simpRangeVecSum_pair rfl rfl panel_L10 panel_L11)) (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl panel_L12 panel_L13) (simpRangeVecSum_pair rfl rfl panel_L14 panel_L15)))) (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl panel_L16 panel_L17) (simpRangeVecSum_pair rfl rfl panel_L18 panel_L19)) (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl panel_L20 panel_L21) (simpRangeVecSum_pair rfl rfl panel_L22 panel_L23))) (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl panel_L24 panel_L25) (simpRangeVecSum_pair rfl rfl panel_L26 panel_L27)) (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl panel_L28 panel_L29) (simpRangeVecSum_pair rfl rfl panel_L30 panel_L31))))) (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl panel_L32 panel_L33) (simpRangeVecSum_pair rfl rfl panel_L34 panel_L35)) (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl panel_L36 panel_L37) (simpRangeVecSum_pair rfl rfl panel_L38 panel_L39))) (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl panel_L40 panel_L41) (simpRangeVecSum_pair rfl rfl panel_L42 panel_L43)) (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl panel_L44 panel_L45) (simpRangeVecSum_pair rfl rfl panel_L46 panel_L47)))) (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl panel_L48 panel_L49) (simpRangeVecSum_pair rfl rfl panel_L50 panel_L51)) (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl panel_L52 panel_L53) (simpRangeVecSum_pair rfl rfl panel_L54 panel_L55))) (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl panel_L56 panel_L57) (simpRangeVecSum_pair rfl rfl panel_L58 panel_L59)) (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl panel_L60 panel_L61) (simpRangeVecSum_pair rfl rfl panel_L62 panel_L63)))))) (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl panel_L64 panel_L65) (simpRangeVecSum_pair rfl rfl panel_L66 panel_L67)) (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl panel_L68 panel_L69) (simpRangeVecSum_pair rfl rfl panel_L70 panel_L71))) (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl panel_L72 panel_L73) (simpRangeVecSum_pair rfl rfl panel_L74 panel_L75)) (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl panel_L76 panel_L77) (simpRangeVecSum_pair rfl rfl panel_L78 panel_L79)))) (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl panel_L80 panel_L81) (simpRangeVecSum_pair rfl rfl panel_L82 panel_L83)) (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl panel_L84 panel_L85) (simpRangeVecSum_pair rfl rfl panel_L86 panel_L87))) (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl panel_L88 panel_L89) (simpRangeVecSum_pair rfl rfl panel_L90 panel_L91)) (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl panel_L92 panel_L93) (simpRangeVecSum_pair rfl rfl panel_L94 panel_L95))))) (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl panel_L96 panel_L97) (simpRangeVecSum_pair rfl rfl panel_L98 panel_L99)) (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl panel_L100 panel_L101) (simpRangeVecSum_pair rfl rfl panel_L102 panel_L103))) (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl panel_L104 panel_L105) (simpRangeVecSum_pair rfl rfl panel_L106 panel_L107)) (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl panel_L108 panel_L109) (simpRangeVecSum_pair rfl rfl panel_L110 panel_L111)))) (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl panel_L112 panel_L113) (simpRangeVecSum_pair rfl rfl panel_L114 panel_L115)) (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl panel_L116 panel_L117) (simpRangeVecSum_pair rfl rfl panel_L118 panel_L119))) (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl panel_L120 panel_L121) (simpRangeVecSum_pair rfl rfl panel_L122 panel_L123)) (simpRangeVecSum_pair rfl rfl (simpRangeVecSum_pair rfl rfl panel_L124 panel_L125) (simpRangeVecSum_pair rfl rfl panel_L126 panel_L127)))))))).trans rfl

end

#print axioms chi12Simpson13Sum
end ExactFlickerTheorem.Research.PrefixGoal
