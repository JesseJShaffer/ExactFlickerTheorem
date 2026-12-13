module

public import Goldbach.Research.JhObstruction.JhM6Packet
public import Goldbach.Research.JhObstruction.JhRelayAnchors
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.FirstWave

@[expose] public section

/- The digits below are reproducible with m6_anchor.py. Each packet checks
   as a kernel equality. The first interval uses a shorter factorial. -/
theorem packet_before_0 : Covers30 1 1 13 :=
  packet_cover 1 1 13 30 124731849724305331 (F := Nat.factorial 30) rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)

theorem packet_before_1 : Covers30 1 13 360 :=
  Covers30.join (packet_cover 1 13 77 367 1184537613693167011902594846628697920031096662114241721171826116252967477723916564751732405337 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 1 77 141 367 1428216106134305924035567221616438473219961358713172008690351764527630646591018304530623067931 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 1 141 205 367 1191922627701389205623758968464078879470397061437737077855392556317687541778386469058262165331 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 1 205 269 367 14934033960915358761355136621539944116997202610745401144047933954356736353623882690492698300411 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 1 269 333 367 8051410675357964056567933737537733098760078303689591896040354932177960902444018540427692152341 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  packet_cover 1 333 360 367 364682821377729337011728273645998417427 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)

theorem packet_before : Covers30 1 1 360 :=
  Covers30.join packet_before_0 <| packet_before_1

theorem packet_after_0 : Covers30 1 361 523 :=
  Covers30.join (packet_cover 1 361 425 367 1425913135285714707482998609675965020494453181192128405232114321208815305300815918890759229931 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 1 425 489 367 15313019478358387665334783123490841104558237286071963956099767614030463575659812591727394526937 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  packet_cover 1 489 523 367 7605831501960646068485450357290326684934149160303 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)

theorem packet_after : Covers30 1 361 523 :=
  packet_after_0

theorem packet_dual_0 : Covers30 2 1 13 :=
  packet_cover 2 1 13 30 254633315640408097261 (F := Nat.factorial 30) rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)

theorem packet_dual_1 : Covers30 2 13 525 :=
  Covers30.join (packet_cover 2 13 77 367 10736228293720510438358180353169259457876038980635647021495502985378774830778345220774016589964953905464537697267 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 77 141 367 11826510445463675789102836517917579047754427165048991021692133747747458395421190345028266999559466653549024299661 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 141 205 367 10753534599313011078953489356629367306860400516105788237385790840869847558146342270908689711074859446290821857261 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 205 269 367 137451409205900610576522121253970656970059851409911337192996101718475662604889125645643474150030044039913944076621 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 269 333 367 74075936615930225037826914277115266415756112497536510017097876765610057846098683882657453581053362332932438837271 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 333 397 367 76187773128806900487600132434085887075343526236351555757571932729380118359524579436970855752166793055453144976637 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 397 461 367 75864705330076486598883430734415330978769965532680362322879513661312010336893739043777046144378446240643717835673 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  packet_cover 2 461 525 367 80410446009094989701432977569349245266855026070673094225029709639406087999808518538480758303650729630366603936381 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)

theorem packet_dual_2 : Covers30 2 525 1037 :=
  Covers30.join (packet_cover 2 525 589 367 181754430460772458857410739039370609130616127880091269591545651811588367391265481944510694268238921076650024449631 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 589 653 367 116302786327112261915980753275149700318524011440052427232057918713325339636010036457016592919989641382205072401631 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 653 717 367 13585967878596623604388761154004362359872334653640867717635864640347116829441330954932404279700123585368196578067 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 717 781 367 179689999786400745002660995090805716232972074114192194865089319830869980914318169466318438061758910365863334162227 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 781 845 367 12495402120117683746871470314312384671707195005455521549105816489550814999682886049435104701344968710138278721981 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 845 909 367 10766339364423916416014594723962990911281637723316430357875118082632489496026066242827232986424642845537451276267 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 909 973 367 74076236462257490935584400790297064711319917252590214542856215193564512692231045363913474128404802993134686162941 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  packet_cover 2 973 1037 367 10771914224220951165329402410753892881851761908204377783633216660507128683490203502004272758735726879750545675661 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)

theorem packet_dual_3 : Covers30 2 1037 1549 :=
  Covers30.join (packet_cover 2 1037 1101 367 137416220267252294239769231155059704517507367379363061990258473476701517518302279401779399388677477941441172289631 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 1101 1165 367 201841991208678253223971548418765516389452976660020104575258650451704286931965936282859516179056995265646172828267 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 1165 1229 367 75835869616627178354143165129609862849661163512852659034046938421883681451601534917713299687440502339945364182871 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 1229 1293 367 75149202587065041226492889987921196035230530096411444853516570308761764290520387055572657519030128687238183131661 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 1293 1357 367 144823522802322966695273255411777967024638803813015159882165708643799100763403416269850871603904401894166297899661 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 1357 1421 367 116350785087433196151019984481992643823739886619702693092980024096324011996920318447103137813749139510513297980289 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 1421 1485 367 116368192262104880894964355553006072412168880413411645723076299850878180783800897665437093255676097977820433697631 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  packet_cover 2 1485 1549 367 10735646830435379117183792841410380422328571145231181106101859624356397709004341760826201166503375316222322321633 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)

theorem packet_dual_4 : Covers30 2 1549 2061 :=
  Covers30.join (packet_cover 2 1549 1613 367 117387786921251947849747890704297752390039832116969831633994719982178246399873383146235267089169071427748811340821 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 1613 1677 367 75836175889413197711383027387407681493990782654598440092749826011272084542414044054566619554556262553643762343827 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 1677 1741 367 11809396512519988477574040522848269979562741283194031793530041861182994073345671558033933506219108510700634561261 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 1741 1805 367 10800448523787650366641737329358487551175354785525426162752397672543447313574651060547866443277448995396753980027 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 1805 1869 367 15680485134399643910412166440649028890707105343433471002703742741508924528918221877258671431080756386368262721261 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 1869 1933 367 139528051890512316095092400848322297546558204827665956511628288055506092672424045206434492059820845091913279435671 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 1933 1997 367 76222468717052243690627368269523447483321392518805708413444444028812433066348133520359932392386897049305236289621 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  packet_cover 2 1997 2061 367 139205284990794141009665784642211105533598078269847027485374677908850669580009367072827237469943386170337088732271 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)

theorem packet_dual_5 : Covers30 2 2061 2573 :=
  Covers30.join (packet_cover 2 2061 2125 367 74094305054671854079053316070242283501160760886530710446595972437401497715297345549823680529939850303188697740467 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 2125 2189 367 75131600000191712552522364323501383817641293189639052215208469087971354449619234134433252602553146270735963622871 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 2189 2253 367 74105550808812678336900120915707036545245866876459653600026616993367526071483795220946243307661809718845305659667 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 2253 2317 367 11809404742462455140573585300637531841627234086449535447499581818062536164627258349591307545158753603459702188271 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 2317 2381 367 119118208310867133191391022441386135422599831031185160522338809048974499092135862716462205003441947078958456731849 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 2381 2445 367 74123169903191585393626347342356366673266688249203360338860969644483803763798647238532215039471843189472331319467 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 2445 2509 367 137416713893210058362575964120272108780320647058396015475289799971993488132200116657811604062116077923528946993621 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  packet_cover 2 2509 2573 367 75132088735177490045418428883662741597137018669570542801803617290844212798243653695866846466871181270764472097627 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)

theorem packet_dual_6 : Covers30 2 2573 3085 :=
  Covers30.join (packet_cover 2 2573 2637 367 76218563681694706113595947997743649822884056937724911413300651965431938842285867457304679017469104493898848336621 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 2637 2701 367 13937858386779351295340084722680379813289617063316807707617605087548698293221907782963884201686309902054218016021 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 2701 2765 367 200821316578238162018301669028471784120872623852549777340507854732632645411869741868409995474071990986190758721861 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 2765 2829 367 179660675580948708408218473815987853421581479212647320986502724394355267873089734515004772762591342643833304118873 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 2829 2893 367 76216918350698034564911179951011632786889012031480487332108017397791428051881509559878397322119484792842966837981 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 2893 2957 367 10800178089867441142619968017809479214713153562542293054092094923025794928125319098652852673545440466182107372643 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 2957 3021 367 181772010569396445154211677217454537644319350233552130807382276400954702010126382946470303899832417259846258299671 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  packet_cover 2 3021 3085 367 329548418093730508613955947909606171074134655962563189984994915458887921046684540379404822653329607191721701122221 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)

theorem packet_dual_7 : Covers30 2 3085 3597 :=
  Covers30.join (packet_cover 2 3085 3149 367 12542012945532877525152023495528395847991528746455899535446971993928869894876912464941675862481684109909008422861 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 3149 3213 367 179708089562387030130162207430674013697072991890410477969971583622630501203507415947830108849227625402375844540387 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 3213 3277 367 179643869712446736723478153738961470539909391716802786711336683404273218155885115573680430167487996730439577036271 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 3277 3341 367 76217493298797354904122368805740246058104142939026573930313240559806719040450561207408622012557567933813549217627 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 3341 3405 367 12495094299688090075302029293180397824616087836449472023712087557307479878569039381887328733044388682767623132027 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 3405 3469 367 75835405478693193768672458524543895305973168206127823684582250068979344822142626786169549373375243261062387921271 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 3469 3533 367 76204883893046421258969689920696543373097616667460549427704661464899991509649121916254214072134308094648070197637 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  packet_cover 2 3533 3597 367 11808907914214973909648840598600032086030985104094272273518084384427130870521124578835235297868820360683565005867 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)

theorem packet_dual_8 : Covers30 2 3597 4109 :=
  Covers30.join (packet_cover 2 3597 3661 367 77243265505463447348901606821790666543395574910759073796124598763130515954157275355624420547915234308799141835673 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 3661 3725 367 11809209253060271520589691380940875658991751359565874435752596370355357682253101663613725419840356087009941436381 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 3725 3789 367 75865011442236154379795827765367731281487069540115330249095037736115575820838159451470295302531783302235467311661 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 3789 3853 367 13585969509091543168459384067638672401615553871934827408820422388145492963265535593504846832722964988648766140633 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 3853 3917 367 187755223728531770696479696202288130765766112478996427925343745902771999748828664119800967674994581416660776753867 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 3917 3981 367 182862879178101188312833151848881373358334211038072432634583943198895947120066038209146226873472488394514901755661 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 3981 4045 367 10754627604364438970671751519471806862318981951258747955297341947836089124329181495333315367843322748024505416557 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  packet_cover 2 4045 4109 367 201842377177198666087719851549572288731951836872988731442518484927584927508016837843381584269561236711058214176981 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)

theorem packet_dual_9 : Covers30 2 4109 4484 :=
  Covers30.join (packet_cover 2 4109 4173 367 242984444648628151726490190373551645415635228671473336652656503810394412259673687780313242611728382831688288768039 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 4173 4237 367 10766921126977739792911376009483102478261475738617269832778091339085049153960471669721989864631350589405899311667 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 4237 4301 367 10736246295569749444564394169970787585840633673495653144044846722838789258243977554127049042340408620651737741433 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 4301 4365 367 80445639978163529921993124563227647139190303972318203335088612455789626762162546306252677087839455171643385681267 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  Covers30.join (packet_cover 2 4365 4429 367 117464024915850105260922253254251256399323163303025249386122399558635390604406269449849209801900675783157078779667 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)) <|
  packet_cover 2 4429 4484 367 13812012395318464235110005483035744101725850283139554591295802159231747505434615479169911783157877 packet_anchor_eq (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (by rfl)

theorem packet_dual : Covers30 2 1 4484 :=
  Covers30.join packet_dual_0 <| Covers30.join packet_dual_1 <| Covers30.join packet_dual_2 <| Covers30.join packet_dual_3 <| Covers30.join packet_dual_4 <| Covers30.join packet_dual_5 <| Covers30.join packet_dual_6 <| Covers30.join packet_dual_7 <| Covers30.join packet_dual_8 <| packet_dual_9

theorem m6_single_thirty : 523 ≤ JhSq 30 1 := by
  obtain ⟨ht,hb,hg,_⟩ := first_gap_obstruction (W := 30) (h := 1) (by norm_num) (by norm_num)
  by_contra! hl
  rcases lt_trichotomy (JhSq 30 1) 360 with he|he|he
  · exact packet_before _ ht he hb
  · rw [he] at hg
    have hs : Nat.sqrt (360*30) = 103 :=
      le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))
    unfold SquareGap at hg
    simp only [hs] at hg
    norm_num at hg
  · exact packet_after _ he hl hb

theorem m6_dual_thirty : 4484 ≤ JhSq 30 2 := by
  obtain ⟨ht,hb,_⟩ := first_gap_obstruction (W := 30) (h := 2) (by norm_num) (by norm_num)
  exact le_of_not_gt fun he => packet_dual _ ht he hb

open PrimePulseGenerator.RecursivePrimeWaveBankPromotion

theorem m6_prefix (h : 57174 ≤ JhSq (genPrimorial 3) 2) : PrefixAnchors := by
  rw [genPrimeAt_small_values.2.2.2.2.2] at h
  exact ⟨m6_single_thirty,m6_dual_thirty,h⟩

end

end ExactFlickerTheorem.Research.FirstWave
