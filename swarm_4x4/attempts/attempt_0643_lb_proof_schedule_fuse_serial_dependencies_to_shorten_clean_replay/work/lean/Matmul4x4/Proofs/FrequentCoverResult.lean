import Matmul4x4.Proofs.LeafCharacterInverses
import Matmul4x4.Proofs.StrictIncidence
import Matmul4x4.Proofs.FreshForms
import Matmul4x4.Proofs.InverseLeaf

section
namespace Matmul4x4.Proofs.InverseTripleSurplus
open Pigeonhole Algebra CharacterRows CharacterIntersection

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

private abbrev orbitCount := 276
private def tripleBits : Nat := 0xeb7872d42db1fe5984e43952fdaf86a41831b96a65984754cb8f86c51f21d97dc3872632ea8ca7c51831fdafc9cb8ea8fc9ca7a41f21dc3b53ba2d42b96c64e43e91ed6fe5c64754ed6a65952e91eb7f73ba2632d97f73b53db1000000000000
private def badMasks : Nat := 0xf000cc00c300c0c0c030c00cc003c000aa00a500a0a0a050a00aa005a00099009600909090609009900690008888884488228811880084848448842184128400828282418228821482008181814281248118810080808040802080108008800480028001800069006600609060606009600660005a00550050a05050500a50055000488448484821481248004488444444224411440042814242422442184200418241414128411441004080404040204010400840044002400140003c00330030c03030300c3003300028822841282828142800248124422424241824002288224422222211220021842148212121122100208020402020201020082004200220012000188118421824181818001482144114281414140012841248122112121200118811441122111111001080104010201010100810041002100110000f000cc00c300c0c0c030c000aa00a500a0a0a050a00099009600909090609000880084008200810080808040802080108000690066006090606060005a00550050a0505050004800440042004100408040404020401040003c00330030c0303030002800240022002100208020402020201020001800140012001100108010401020101010000f000cc00c300c000aa00a500a000990096009000880084008200810080006900660060005a0055005000480044004200410040003c003300300028002400220021002000180014001200110010000f000c000a00090008000600050004000300020001
private def escapeChars : Nat := 0x3312b121656121143333e345711553b3531711732111111121167382517232611c53211741117ca1427111231111111251e31618f132161a43215417131112111123611612311715144d221111113112419212f4316113121111311123161229221111112113d13113121111111111131111114111511111113121111111111111111111111111111111
private def choiceBits : Nat := 0x80005c444040084c044448800161405003c19c002475488040c988440041484090404480c044200411c051008050901480d89850d0406034804050044400400c100004c00200130011104010041c4010d03c24b400004000454441001060700c510885cc8240b30c4040400c116121000055003011c1010083c12f440041000052cc05841050441004d849d00260a3b0104044800644410040288454172871300274931004444000014041000050401011c0410002409300045440101060603040c884440040400000404000040608488001280402011c44a1111018841518502889a8a4800118444003008800000c4021030c000013105048930c5c20b36ca000030c40216279804416004c610209088a8ab04840020848090509402061e0206981c90803012c4000010840020109804cd9801400a179200a151090000108804e02c94404260050073a09100e66aca00406084001010940001100502101090002011c4004150850206168a048898844000108400001084080000008d40014840100121483001008e48c4030888c144480001004098cc54080100028a518010032408228800000080101210480d1e464d181c1288b1502308001200436041990d040642498889508b20012849000148416466104c4061010d70a1108c20a9e44c40610040100110480101014910011088200120484141010d0406024888894448000100480001004410002004c1c046811b043288a1c020c4000000849800644001000202910033033b022200000000012806680341c0010100007c0ba8c12841000048006030210143360205f0307c80e0312000403000001000200001000101100030002001200041c001010b06020488c04440000000000000000500404c841220200800233082876c00c4882c44840020008500005c0b010322878988880106074a8500004880e063200542a00284436000c1c2ab4a844060008410001004010002851000108820032084414000c10607028488884484000000840000008300122c010110420381508f0d8a124e4100104c013020100002622204032c87c1066e0200006000001010100001100201101010003012200081500301061e0204881c4440001000000010000142706100c0b13c0344748b05c0b8484140704801200058010100410100005c03200128034140890106064a05888848410000480100004800606010004260010170a01000e06120004360010146660204c0a8444040600000406000000201010254442004decc65401200210698cc9d011a07100110001000a0412103aacee84020012000504011011606100498cc544010001000100010025180010dde8b428111000108cd8925c3060a2200010121004140010106060204cd8845400100010001000100bb883308b889fc8030013002518011011a07120598885c811000100110001000a1412103260a2208a889e440200120002001200e8b888bc247440304898885c0414001004140010d8a8a4a41060602010606020488884444888844400000000
private def indices : Array Nat := #[
  0x714360d007d3d9e4ee773c9ecfa8041a1ae286addb8d46832990c264309a0ca6e3521ab78337126b056aa5429d54ab53aa16e419609380351607648a2d0a7f48a2d0a7f8035160767d3415a912e9c0d66748ab5a0fa339ace05d7b329528b38128b25354a2decca2c94ce04a793214285359647845643c90aa12c9ac8a3c773093a7f3394c8a33773093a7f3394c8a3377321529148aa590ee120bc582a150b05e24793095a8b56a2de4c217864441e110785e197b3413a85683d90a9d160882216110b02c117d329427f7d329427f150782c0c150782c0c80371b90033964b26715088442a038281407833520cd43594cd65316078581e05010140486c3560b0381c08a45178bc2c16050280402712dd26762e928783312064220c038100400,
  0x71c360eff7dbd5e6ed79bb5f6f583bfdc70d86ae1b6d567b2d8ec361b1d96cf6ab6d710d83b6d28b0572a1449c572a1449c83b6d28b07fb5560774823108804624100846abfceeb07db3d5c902f1c0d86657241f6cf36198bc707ab2d508c3812cb054462a196f52a160967079b1d4484361607a4579b1d4484361607a4576b0d3880331508a3461bb5009c2a198684579b0d5c8c57231e6c3128bc5a29168a44a2f76b1d5090482a18eed17868421f0f884342f7db2d44807db2d44801688424161688424167ab3d388467bd5089c1487c2c0d0f8a41a1683b560ed536150d8541687c5a1f04028100a7fb6db6ff33160b066148844229050140a0a71ae128772f12c7a3412868240d04014020286c3560b0381c08a45178bc2c16050280402,
  0x7243a0cff7e3e1e0ec7c3f1d8f087391ff06872e5b6d4693318cc0693318cc0872e5b6d48336d2ab155a9d469f4fa8d4eab58a55b7067fb51627847a250e8143a051e89589e1fed47e349568f2f9c4d666693f11eab3897ccc6b7c3314e8938930b0537c3314e8938930b053783194687359607c4643a8d8cf0230f8b06b763013e813314c8c354fa05d8c0230d4cc537c3493e87693e10e9f130c0582918098522c7e33146817e33146811806c421e1806c421e763194e8f47a9d8cec1608426170b84c422c78301568955a25e0c0148782e0e0b838521e8743962b1389c48c46180c02e1704824140a722e52a782f9307c351306c260e0480c0a047fb6db6ff33160b066148844229050140a0a833520cd43594cd65316078581e050101404,
  0x72c3a0f007ebdde2eb7ebdde2eb72c3a0f00872e9b8d568b358ac166b4582c55d439aadc83b712cb156299489e5227958a64b2c60edc803556279472290c8241219148e3cac5ab007eb45588e301c4d8677eb45588e301c4d8677bb354c8a38934b25466bdd14a6269c4a85978b154886361647e4652219e2c51f918d85975b053c82339508c364127982eb1b118a8677eb3548827eb354882138c05a2a138c05a2a7bb453c8668bdd0c9e18070441f0e0c03e2278b05588a56229e2c11688828170a05c5a2275b154c8e472998aeb1507c2e0f0785c3e2a72ae92c79301347e3613870280f0302410078743962b1389c48c46180c02e1704824140a83b560ed536150d8541687c5a1f04028100a80371b90033964b26715088442a038281407,
  0x7343e11027d3d5e0eb814221ee675bc1eafa87aedbcd667b298ac06f35a1ebb62b019eca843792eb255a99429c6f4216497532ad38a181359647a47225087f81359647a47225087f7d33d568e309c8da69349b4e461472ad9efa7ab294c8939138b6552d954e44e53225eaca7831542843696c80472d9b48e4062bc108a175b01387f349548e37349548e3775b01387f81379bd023496cb669140c46228150a4522a8435a10d636954da5518874621d0f8783e1e87c3d64b2391c88e47188c42a150b85c2c16732ed2e7a309388037140742a0b078381a0c75b154c8e472998aeb1507c2e0f0785c3e2a78301568955a25e0c0148782e0e0b838521e7ab3d388467bd5089c1487c2c0d0f8a41a167d329427f7d329427f150782c0c150782c0c,
  0x73c3e13017dbd9e2ec84c05cf0f78bb1f6f687af1bad76832d8cc16bb75790f60b1996d084b7530b25629d449d84b7530b25629d449d80b5d647b47a290a806bc04f6b24523d00857db41588f311c8dc68371a0c4725623df6d07b32d4e8a3913cb4562b1689e724529d96f678b19448537168824737168824778b194485763053a80341588e382b1a0704760bb1009d84b5e12d737158dc56158c45631168b05a2c80b75bb0134168b46818880403111084422273af1307b3113c82381588020150a04c241187c3d64b2391c88e47188c42a150b85c2c1678b05588a56229e2c11688828170a05c5a22763194e8f47a9d8cec1608426170b84c422c7db2d44807db2d44801688424161688424167b3413a85683d90a9d160882216110b02c11,
  0x7444211017e3dde4ed883a203087bbf1daf2882f5bad668b318ec2882f5bad668b318ec28437532b356aa1469e59a65bb084f28d50ad80b59667c4822d0c81599f202d643205208b7e3455a90319ccda683998cd06d68bf120ad7bb31508b39940b45539940b4557bb31508b7931d468636968844824108b46d4328d8ef276b093c81341549039240e4d0554f205dac28844166b3399cc9048170b86231180c05e2f742f5327c31940843917060401d0e06c341980b75bb0134168b4681888040311108442228435a10d636954da5518874621d0f8783e1e7bb453c8668bdd0c9e18070441f0e0c03e227e33146817e33146811806c421e1806c421e76b1d5090482a18eed17868421f0f884342f793095a8b56a2de4c217864441e110785e19,
  0x74c4213027ebe1e6ee74c4213027ebe1e6ee882f9bcd76933590c35f441aede66b4986c884b7934b3572a5489f4d2ce12de5227d5ca98135d667d48a310e823eacdaf024121d18917eb495c91321ccdc69321ccdc697eb495c917c335528c39944b656289ccac5b66be118a979b2148873716c864821920dc5b5221de6c87730d3e8234958903a1d120ac694127d86ee74af9347d32144863a118b85628138984a248844166b3399cc9048170b86231180c05e2f84b5e12d737158dc56158c45631168b05a2c81379bd023496cb669140c46228150a4522a7eb3548827eb354882138c05a2a138c05a2a7c3493e87693e10e9f130c0582918098522c79b0d5c8c57231e6c3128bc5a29168a44a2f77321529148aa590ee120bc582a150b05e24,
  0x7544615048242a22ea773b5d8eb75bb1daee88afdc0d87036222bf61b0982c060b0186c28538136b470429689b4fa793a9c4f27d389d82361687e82361687e41205007f41205007f82381c104329d0e865349a0d06933998cc678536214d83a148e8522b154ac552a14ca85388c4568b43a1d08844241208e47231188a45752fd367e3294888321d0e470371b0d468337730d3e8234958903a1d120ac694127d86ee76b093c81341549039240e4d0554f205dac2763053a80341588e382b1a0704760bb1009d75b01387f349548e37349548e3775b01387f75b053c82339508c364127982eb1b118a867763013e813314c8c354fa05d8c0230d4cc5376b0d3880331508a3461bb5009c2a1986845773093a7f3394c8a33773093a7f3394c8a33,
  0x77c46170385c0ddf1179bc9e2f078bc1e6f288b11bed96cb7d89116431d8cc562b198ec885b7d40b485b7d40b45228d44a15228d44a181b6568836cc0d06b443a190a844321d088585b6616d9351d0d474371b4dc6d361acd86b81b7dbf033a15cae742d968b45b2c960b05977b1140833515c76442190882401f8f87a3c88c4568b43a1d08844241208e47231188a4579b2148873716c864821920dc5b5221de6c87931d468636968844824108b46d4328d8ef278b19448537168824737168824778b1944857831542843696c80472d9b48e4062bc108a178b154886361647e4652219e2c51f918d859783194687359607c4643a8d8cf0230f8b06b79b1d4484361607a4579b1d4484361607a45793214285359647845643c90aa12c9ac8a3c,
  0x7a44a1503893d2070a7c3ddecf57bbe1eaf689325bed889325bed866b3196ca66b3196ca8537d4ab55aa95bf0a54aa14ea65329d50a981b616a885aa2206d84622d148945225188b894496ab5379bce874399cce472389c4e0707a3254a8837924ae52289409e4e26930964a81b7dbf033a15cae742d968b45b2c960b0598536214d83a148e8522b154ac552a14ca8537c335528c39944b656289ccac5b66be118a97bb31508b39940b45539940b4557bb31508b7b32d4e8a3913cb4562b1689e724529d96f67ab294c8939138b6552d954e44e53225eaca7bb354c8a38934b25466bdd14a6269c4a8597c3314e8938930b0537c3314e8938930b0537ab2d508c3812cb054462a196f52a16096707b329528b38128b25354a2decca2c94ce04a,
  0x7cc4a17047cc4a17047ebf1f6fa7ebf1f6fa89339c0d967449b2e069345a0cf68b499ed085b8154b5552d616e0572b558ab562ad5cad823656a8d46ad5b30448a411e8e4723d20917cb39548d2e1bcd4653218cc4613017cbc5d894496ab5379bce874399cce472389c4e07085b6616d9351d0d474371b4dc6d361acd86b82381c104329d0e865349a0d06933998cc677eb495c91321ccdc69321ccdc697eb495c917e3455a90319ccda683998cd06d68bf120ad7db41588f311c8dc68371a0c4725623df6d07d33d568e309c8da69349b4e461472ad9efa7eb45588e301c4d8677eb45588e301c4d8677e349568f2f9c4d666693f11eab3897ccc6b7db3d5c902f1c0d86657241f6cf36198bc707d3415a912e9c0d66748ab5a0fa339ace05d,
  0x7f44e26fe8240e0704814060302803fdff0089b4e26d36cb61b2d86bb59aed66ab51aad489c4d5eaf5aad568b459acd64b258ac560b07f34d5e7546a21067e3e9f0f67a3c9e0ee76823656a8d46ad5b30448a411e8e4723d209181b616a885aa2206d84622d148945225188b81b6568836cc0d06b443a190a844321d088582361687e82361687e41205007f41205007f8135d667d48a310e823eacdaf024121d189180b59667c4822d0c81599f202d643205208b80b5d647b47a290a806bc04f6b24523d008581359647a47225087f81359647a47225087f803556279472290c8241219148e3cac5ab007fb51627847a250e8143a051e89589e1fed47fb5560774823108804624100846abfceeb080351607648a2d0a7f48a2d0a7f803516076,
  0x82c4e0b1385c2a170a84c22130883c1a0f0689b69b5137037dbee06f375bade6e36db6dc82b6924af55295409b4d26530974b255289389c4d5eaf5aad568b459acd64b258ac560b085b8154b5552d616e0572b558ab562ad5cad8537d4ab55aa95bf0a54aa14ea65329d50a985b7d40b485b7d40b45228d44a15228d44a18538136b470429689b4fa793a9c4f27d389d84b7934b3572a5489f4d2ce12de5227d5ca98437532b356aa1469e59a65bb084f28d50ad84b7530b25629d449d84b7530b25629d449d843792eb255a99429c6f4216497532ad38a183b712cb156299489e5227958a64b2c60edc8336d2ab155a9d469f4fa8d4eab58a55b70683b6d28b0572a1449c572a1449c83b6d28b08337126b056aa5429d54ab53aa16e4196093,
  0x8643227138944a2311884421f0f8743a1b0d862d9b4d36732588bf5f2f578bb5d2e570b789b69b5137037dbee06f375bade6e36db6dc89b4e26d36cb61b2d86bb59aed66ab51aad489339c0d967449b2e069345a0cf68b499ed089325bed889325bed866b3196ca66b3196ca88b11bed96cb7d89116431d8cc562b198ec888afdc0d87036222bf61b0982c060b0186c2882f9bcd76933590c35f441aede66b4986c8882f5bad668b318ec2882f5bad668b318ec287af1bad76832d8cc16bb75790f60b1996d087aedbcd667b298ac06f35a1ebb62b019eca872e9b8d568b358ac166b4582c55d439aadc872e5b6d4693318cc0693318cc0872e5b6d486ae1b6d567b2d8ec361b1d96cf6ab6d710d86addb8d46832990c264309a0ca6e3521ab7,
  0x70c320afe7cbd1deea74ba1cee672b91c6e28643227138944a2311884421f0f8743a1b0d82c4e0b1385c2a170a84c22130883c1a0f067f44e26fe8240e0704814060302803fdff007cc4a17047cc4a17047ebf1f6fa7ebf1f6fa7a44a1503893d2070a7c3ddecf57bbe1eaf677c46170385c0ddf1179bc9e2f078bc1e6f27544615048242a22ea773b5d8eb75bb1daee74c4213027ebe1e6ee74c4213027ebe1e6ee7444211017e3dde4ed883a203087bbf1daf273c3e13017dbd9e2ec84c05cf0f78bb1f6f67343e11027d3d5e0eb814221ee675bc1eafa72c3a0f007ebdde2eb7ebdde2eb72c3a0f007243a0cff7e3e1e0ec7c3f1d8f087391ff0671c360eff7dbd5e6ed79bb5f6f583bfdc70d714360d007d3d9e4ee773c9ecfa8041a1ae2]

abbrev F := Fin 16
private abbrev Orbit := Fin orbitCount

private def tr (t : F) (k : Fin 4) (j : Nat) : F :=
  let w := tripleBits >>> (12*(4*t.val+k.val))
  ⟨(w >>> (4*j))%16, Nat.mod_lt _ (by decide)⟩

private def get (s : Orbit) : Nat → Nat
  | 0 => (badMasks >>> (16*s.val))%65536
  | 1 => (escapeChars >>> (4*s.val))%16
  | _ => (choiceBits >>> (32*s.val))%4294967296
private def testChar (s : Orbit) : F := ⟨get s 1 % 16, Nat.mod_lt _ (by decide)⟩
private def choice (s : Orbit) (t : F) : Fin 4 :=
  ⟨((get s 2) >>> (2*t.val)) % 4,Nat.mod_lt _ (by decide)⟩

def xor3 (a b c : F) : F := ⟨(a.val ^^^ b.val ^^^ c.val)%16, Nat.mod_lt _ (by decide)⟩

private def orbit (a b c : F) : Orbit :=
  let chunk := indices[a.val]?.getD 0
  ⟨((chunk >>> (9*(16*b.val+c.val)))%512)%orbitCount, Nat.mod_lt _ (by decide)⟩

private theorem allFin {n : Nat} (p : Fin n → Prop) [DecidablePred p]
    (h : (List.finRange n).all (fun i => decide (p i)) = true) : ∀ i, p i :=
  fun i => of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))

private theorem checked_orbit : ∀ a b c : F,
    let s := orbit a b c
    (get s 0).testBit a.val = true ∧ (get s 0).testBit b.val = true ∧
    (get s 0).testBit c.val = true ∧ (get s 0).testBit (xor3 a b c).val = true := by apply allFin; decide

private theorem checked_choices : ∀ s : Orbit, 0 < (testChar s).val ∧ ∀ t : F,
    charBit (testChar s) t = true →
      let k := choice s t
      ∀ j : Fin 3, 0 < (tr t k j.val).val ∧ charBit (tr t k j.val) t = true ∧
        (get s 0).testBit (tr t k j.val).val = false := by apply allFin; decide

private theorem triple_cols : ∀ (t : F) (k : Fin 4) (j : Fin 32),
    inverseColumn (tr t k 0) j ^^^ inverseColumn (tr t k 1) j =
      inverseColumn (tr t k 2) j := by apply allFin; decide

private theorem triple_bits (t : F) (k : Fin 4) (i j : Fin 32) :
    bxor (invForm (tr t k 0) i j) (invForm (tr t k 1) i j) =
      invForm (tr t k 2) i j := by
  have h := congrArg (fun n : Nat => n.testBit i.val) (triple_cols t k j)
  simp only [Nat.testBit_xor] at h
  change bxor ((inverseColumn (tr t k 0) j).testBit i.val)
      ((inverseColumn (tr t k 1) j).testBit i.val) = _
  calc
    _ = (((inverseColumn (tr t k 0) j).testBit i.val) ^^ ((inverseColumn (tr t k 1) j).testBit i.val)) := by
      cases (inverseColumn (tr t k 0) j).testBit i.val <;>
        cases (inverseColumn (tr t k 1) j).testBit i.val <;> rfl
    _ = _ := h

/-- One output character is orthogonal to every tag that can escape a
zero-inverse triple. This works for up to three exceptional characters, or
for four whose binary XOR vanishes (an affine plane). -/
theorem outside_plane (a b c : F) :
    ∃ e : F, 0 < e.val ∧ ∀ t : F, charBit e t = true →
      ∃ f g h : F,
        (∀ u ∈ [f,g,h], 0 < u.val ∧ charBit u t = true ∧ u ∉ [a,b,c,xor3 a b c]) ∧
        qAdd (invForm f) (invForm g) = invForm h := by
  let s := orbit a b c
  obtain ⟨he,hc⟩ := checked_choices s
  refine ⟨_,he,?_⟩
  intro t ht
  let k := choice s t
  have hk := hc t ht
  have hs := checked_orbit a b c
  have out (j : Fin 3) : 0 < (tr t k j.val).val ∧ charBit (tr t k j.val) t = true ∧
      tr t k j.val ∉ [a,b,c,xor3 a b c] := by
    obtain ⟨hp,ha,hb⟩ := hk j
    refine ⟨hp,ha,?_⟩
    intro hin
    have had : (get s 0).testBit (tr t k j.val).val = true := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hin
      rcases hin with h|h|h|h
      · rw [h]; exact hs.1
      · rw [h]; exact hs.2.1
      · rw [h]; exact hs.2.2.1
      · rw [h]; exact hs.2.2.2
    rw [hb] at had
    contradiction
  refine ⟨tr t k 0,tr t k 1,tr t k 2,?_,?_⟩
  · intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with h|h|h
    · subst u; exact out 0
    · subst u; exact out 1
    · subst u; exact out 2
  · funext i j
    exact triple_bits t k i j

private def inHalf (b : F) (xs : List F) :=
  sumList (fun f => if charBit f b then b2n (xs.any (charBit f)) else 0) (finList 16)

private theorem single_even : ∀ b x : F, inHalf b [x] % 2 = 0 := by decide
private theorem double_even : ∀ b x y : F, inHalf b [x,y] % 2 = 0 := by decide

private theorem short_even (b : F) (xs : List F) (h : xs.length ≤ 2) :
    inHalf b xs % 2 = 0 := by
  cases xs with
  | nil =>
    have z : ∀ b : F, inHalf b [] % 2 = 0 := by decide
    exact z b
  | cons a xs =>
    cases xs with
    | nil => exact single_even b a
    | cons c xs =>
      cases xs with
      | nil => exact double_even b a c
      | cons _ _ => simp at h

/-- Sum the active endpoint counts over the eight characters in any binary
affine hyperplane. Each endpoint with at most two incident tags contributes
an even number; equal, zero and duplicate tag bits are also covered. -/
theorem hyperplane_even (b : F) (vertices : List (List F))
    (hd : ∀ xs ∈ vertices, xs.length ≤ 2) :
    (sumList (fun f => if charBit f b then sumList
      (fun xs : List F => b2n (xs.any (charBit f))) vertices else 0) (finList 16)) % 2 = 0 := by
  induction vertices with
  | nil =>
    have h : (fun f : F => if charBit f b then 0 else 0) = (fun _ : F => 0) := by simp
    simp only [sumList_nil, h, sumList_const, Nat.zero_mul]
  | cons x xs ih =>
    have hx := short_even b x (hd x (by simp))
    have htail := ih (fun t ht => hd t (by simp [ht]))
    have e : (fun f : F => if charBit f b then
          sumList (fun ys : List F => b2n (ys.any (charBit f))) (x::xs) else 0) =
      (fun f => (if charBit f b then b2n (x.any (charBit f)) else 0) +
        (if charBit f b then sumList (fun ys : List F => b2n (ys.any (charBit f))) xs else 0)) := by
      funext f
      cases charBit f b <;> rfl
    rw [e,sumList_add]
    unfold inHalf at hx
    omega

private def half (t : F) (n : F → Nat) :=
  sumList (fun f => if charBit f t then n f else 0) (finList 16)

private theorem half_add (t : F) (n m : F → Nat) :
    half t (fun f => n f + m f) = half t n + half t m := by
  unfold half
  rw [← sumList_add]
  congr 1
  funext f
  cases charBit f t <;> rfl

private def delta (f : F) : F → Nat := fun e => if e=f then 1 else 0

private theorem half_delta : ∀ t f : F, half t (delta f) = b2n (charBit f t) := by decide
private theorem half_baseline : ∀ t : F, (half t (fun e => if e.val=0 then 0 else 32))%2=0 := by decide
private theorem parity_bit (x y z d : Bool) (h : (b2n x + b2n y + b2n z + b2n d)%2=0) :
    bxor (bxor x y) z = d := by revert h; cases x <;> cases y <;> cases z <;> cases d <;> decide

private theorem xor_basis : ∀ (a b c : F) (i : Fin 4),
    let t : F := ⟨(2 ^ i.val)%16, Nat.mod_lt _ (by decide)⟩
    bxor (bxor (charBit a t) (charBit b t)) (charBit c t) = charBit (xor3 a b c) t := by decide

private theorem basis_unique : ∀ x y : F,
    charBit x 1 = charBit y 1 → charBit x 2 = charBit y 2 →
    charBit x 4 = charBit y 4 → charBit x 8 = charBit y 8 → x=y := by decide

/-- At four single-character excesses, binary evenness forces the four
exceptional indices to be the vertices of one affine plane. -/
theorem fourth_character (a b c d : F) (size : F → Nat)
    (hs : ∀ f, size f = (if f.val=0 then 0 else 32) +
      delta a f + delta b f + delta c f + delta d f)
    (he : ∀ t, (half t size)%2=0) : d=xor3 a b c := by
  have hbit (t : F) : bxor (bxor (charBit a t) (charBit b t)) (charBit c t) = charBit d t := by
    have h := he t
    have hb := half_baseline t
    rw [funext hs] at h
    simp only [half_add,half_delta] at h
    apply parity_bit
    omega
  have coord (i : Fin 4) :
      let t : F := ⟨(2^i.val)%16, Nat.mod_lt _ (by decide)⟩
      charBit d t = charBit (xor3 a b c) t := by
    exact (hbit _).symm.trans (xor_basis a b c i)
  exact basis_unique _ _ (coord 0) (coord 1) (coord 2) (coord 3)

end Matmul4x4.Proofs.InverseTripleSurplus
end

section
namespace Matmul4x4.Proofs.FrequentLeafSurplus
open Pigeonhole Algebra CharacterRows CharacterCount CharacterIntersection InverseLeaf
open SaturatedLeafRows
open Classical

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem singleTest : (finList 16).all (fun a => decide
    (sumList (fun f => b2n (charBit f a)) (finList 16) ≤ 8)) = true := by decide
private theorem doubleTest : (finList 16).all (fun a => (finList 16).all (fun b => decide
    (sumList (fun f => b2n (charBit f a || charBit f b)) (finList 16) ≤ 12))) = true := by decide
private theorem singleCount (a : Fin 16) : sumList (fun f => b2n (charBit f a)) (finList 16) ≤ 8 :=
  of_decide_eq_true (forall_fin_of_all _ singleTest a)
private theorem doubleCount (a b : Fin 16) :
    sumList (fun f => b2n (charBit f a || charBit f b)) (finList 16) ≤ 12 :=
  of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _ doubleTest a) b)

def LeafHit (size : Fin 16 → Nat) := ∀ e : Fin 16, 0 < e.val →
  ∃ (t : Fin 16) (u v : LinVec), charBit e t = true ∧ ∀ f : Fin 16, 0 < f.val →
    charBit f t = true → size f = 32 → pairing v (applyForm (invForm f) u) = true

def TripleSurplus (n : Nat) := ∀ size : Fin 16 → Nat, (∀ f : Fin 16, 0 < f.val → 32 ≤ size f) →
    LeafHit size → n ≤ sumList size (finList 16)

def ShortEven := ∀ ts : List (Fin 16), ts.length ≤ 2 → ∀ b,
  halfSum charBit b (fun f => b2n (ts.any (charBit f))) % 2 = 0

/-- At most 38 products force the shared (non-leaf) operand count below 32. -/
theorem shared_small (ws : List (LinVec × LinVec)) (rows : List Row)
    (he : rows.map (fun r => (r.u,r.v)) = ws)
    (hspan : ∀ i j : Fin 4, InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j))
    (hp : ws.length ≤ 38) : 2*rows.length < 32 + distinctCount rows Row.u Row.v := by
  classical
  obtain ⟨ks,hD,hks⟩ := distinct_cover rows Row.u Row.v
  have hmem : ∀ w ∈ ws, w.1 ∈ ks ∧ w.2 ∈ ks := by
    rw [← he]; intro w hw
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
    exact hks r hr
  have ht := FreshForms.frequent_operand_cover ws ks [] hspan hmem (by simp) (by simp)
  simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at ht
  have hs := StrictIncidence.strict_cover ws ks hspan hmem (by omega)
  have hlen : rows.length = ws.length := by rw [← he,List.length_map]
  omega

/-- Sufficient scalar condition for the non-leaf endpoint cover to have size below 32. -/
def Visible (products frequent : Nat) : Prop := products ≤ 38 ∨
  4*products < 32 + (120+frequent+(frequent+3)/4) + 2*frequent

theorem frequent_shared_small (ws : List (LinVec × LinVec)) (rows : List Row) (freq : List LinVec)
    (he : rows.map (fun r => (r.u,r.v)) = ws)
    (hspan : ∀ i j : Fin 4, InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j))
    (nd : freq.Nodup)
    (hf : ∀ e ∈ freq, 4 ≤ (ws.filter (fun w => decide (w.1=e ∨ w.2=e))).length)
    (hv : Visible ws.length freq.length) :
    2*rows.length < 32 + distinctCount rows Row.u Row.v + 2*freq.length := by
  rcases hv with hp|hq
  · have := shared_small ws rows he hspan hp; omega
  · obtain ⟨ks,hD,hks⟩ := distinct_cover rows Row.u Row.v
    have hmem : ∀ w ∈ ws, w.1 ∈ ks ∧ w.2 ∈ ks := by
      rw [← he]; intro w hw
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
      exact hks r hr
    have ht := FreshForms.frequent_operand_cover ws ks freq hspan hmem nd hf
    have hlen : rows.length = ws.length := by rw [← he,List.length_map]
    omega

/-- Transfer a character-wise inverse-triple surplus to the same cover used
for the independent frequency charge. -/
theorem physical_data
    (ws : List (LinVec × LinVec)) (ks freq : List LinVec)
    (hspan : ∀ i j : Fin 4, InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j))
    (hk : ∀ w ∈ ws, w.1 ∈ ks ∧ w.2 ∈ ks)
    (hnd : freq.Nodup)
    (hfreq : ∀ e ∈ freq, 4 ≤ (ws.filter (fun w => decide (w.1 = e ∨ w.2 = e))).length)
    (hp : Visible ws.length freq.length) : ∃ size : Fin 16 → Nat,
      (∀ f : Fin 16, 0 < f.val → 32 ≤ size f) ∧ LeafHit size ∧
      sumList size (finList 16) + 5*freq.length ≤ 4*ks.length + 8*ws.length ∧
      (ShortEven → sumList size (finList 16) + 5*freq.length = 4*ks.length + 8*ws.length →
        ∀ b, halfSum charBit b size % 2 = 0) := by
  classical
  obtain ⟨rows, hm, he⟩ := expansion_exists ws hspan
  have hlen : rows.length = ws.length := by rw [← hm, List.length_map]
  have hh (r : Row) (hr : r ∈ rows) : r.u ∈ ks ∧ r.v ∈ ks := by
    apply hk (r.u,r.v); rw [← hm]; exact List.mem_map.mpr ⟨r,hr,rfl⟩
  have full (f : Fin 16) (hf : 0 < f.val) (ys : List LinVec)
      (hy : ∀ s ∈ rows, charBit f s.tag = true → s.u ∈ ys ∧ s.v ∈ ys) : 32 ≤ ys.length := by
    obtain ⟨_, hab,hba⟩ := f16Mat_invertible f hf
    apply invertible_mat4_imDim_32 hab hba
    intro i; rw [← he]; exact selected_iota f rows ys hy i
  let active (f : Fin 16) := activeKeys charBit f ks (occ rows Row.u Row.v Row.tag)
  have cover (f : Fin 16) (s : Row) (hs : s ∈ rows) (hb : charBit f s.tag = true) :
      s.u ∈ active f ∧ s.v ∈ active f := by
    exact ⟨mem_activeKeys charBit f ks _ _ s.tag (hh s hs).1
                (List.mem_append_left _ (List.mem_map.mpr ⟨s,hs,rfl⟩)) hb,
             mem_activeKeys charBit f ks _ _ s.tag (hh s hs).2
                (List.mem_append_right _ (List.mem_map.mpr ⟨s,hs,rfl⟩)) hb⟩
  have hfreq' (k) (h : k ∈ freq) : 4 ≤ (rows.filter (fun r => decide (r.u = k ∨ r.v = k))).length := by
    have hh' := hfreq k h
    rw [← hm] at hh'
    simpa [List.filter_map,Function.comp_def] using hh'
  refine ⟨fun f => (active f).length, (fun f hf => full f hf (active f) (cover f)), ?_, ?_⟩
  ·
    intro e he'
    obtain ⟨k,r,pre,post,hbit,hsplit,orient,other⟩ := active_leaf_frequent charBit rows Row.u Row.v
      Row.tag full e he' freq hnd hfreq' (frequent_shared_small ws rows freq hm hspan hnd hfreq hp)
    have mem : r ∈ rows := by rw [hsplit]; exact List.mem_append_right _ (List.Mem.head _)
    have uniq (s : Row) (hs : s ∈ rows) : s = r ∨ (s.u ≠ k ∧ s.v ≠ k) := by
      rw [hsplit] at hs
      rcases List.mem_append.mp hs with h|h
      · exact Or.inr (other s (List.mem_append_left _ h))
      · rcases List.mem_cons.mp h with h|h
        · exact Or.inl h
        · exact Or.inr (other s (List.mem_append_right _ h))
    have side (v : LinVec) (hmem : r.u = k ∨ r.v = k)
        (hn : ∀ s ∈ rows, (s.u = k → s.v = v) ∧ (s.v = k → s.u = v)) :
        ∀ f : Fin 16, 0 < f.val → charBit f r.tag = true → (active f).length = 32 →
          pairing v (applyForm (invForm f) k) = true := by
      intro f hf hb hsz
      have hka : k ∈ active f := hmem.elim (fun h => h ▸ (cover f r mem hb).1)
        (fun h => h ▸ (cover f r mem hb).2)
      apply pairing_of_leaf f hf rows (active f) k v _ hka hsz (cover f) hn (he f)
      rw [he, ← form_eq]; exact apply_inverse f hf k
    rcases orient with ⟨hu,hv⟩|⟨hv,hu⟩
    · refine ⟨r.tag,k,r.v,hbit,side r.v (Or.inl hu) ?_⟩
      intro s hs; rcases uniq s hs with rfl|⟨l,r⟩
      · exact ⟨fun _ => rfl, fun h => (hv h).elim⟩
      · exact ⟨fun h => (l h).elim, fun h => (r h).elim⟩
    · refine ⟨r.tag,k,r.u,hbit,side r.u (Or.inr hv) ?_⟩
      intro s hs; rcases uniq s hs with rfl|⟨l,r⟩
      · exact ⟨fun h => (hu h).elim, fun _ => rfl⟩
      · exact ⟨fun h => (l h).elim, fun h => (r h).elim⟩
  · have h0 : ∀ a : Fin 16, charBit 0 a = false := by decide
    constructor
    · have h := activeKeys_frequent_bound charBit singleCount doubleCount h0 rows Row.u Row.v
        Row.tag ks hh freq hnd hfreq'
      change sumList (fun f => (active f).length) (finList 16) + 5*freq.length ≤ _ at h
      omega
    · intro short tight b
      have dense : ∀ b, halfSum charBit b (fun f => if f = 0 then 0 else 1) % 2 = 0 := by decide
      apply activeKeys_frequent_even charBit singleCount doubleCount h0 rows Row.u Row.v
        Row.tag ks hh freq hnd hfreq' short dense _ b
      change sumList (fun f => (active f).length) (finList 16) + 5*freq.length = _
      omega


def TripleSurplusParity := ∀ size : Fin 16 → Nat, (∀ f : Fin 16, 0 < f.val → 32 ≤ size f) →
  LeafHit size → (sumList size (finList 16) = 484 → ∀ b, halfSum charBit b size % 2 = 0) →
  485 ≤ sumList size (finList 16)

theorem frequent_cover_five (short : ShortEven) (htr : TripleSurplusParity)
    (ws : List (LinVec × LinVec)) (ks freq : List LinVec)
    (hspan : ∀ i j : Fin 4, InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j))
    (hk : ∀ w ∈ ws, w.1 ∈ ks ∧ w.2 ∈ ks)
    (hnd : freq.Nodup)
    (hfreq : ∀ e ∈ freq, 4 ≤ (ws.filter (fun w => decide (w.1 = e ∨ w.2 = e))).length)
    (hp : Visible ws.length freq.length) : 485 + 5*freq.length ≤ 4*ks.length + 8*ws.length := by
  obtain ⟨size,hpos,hit,hbudget,even⟩ := physical_data ws ks freq hspan hk hnd hfreq hp
  apply Classical.byContradiction; intro hn
  have h5 := htr size hpos hit (fun h => even short (by omega))
  omega

end Matmul4x4.Proofs.FrequentLeafSurplus
end

section
namespace Matmul4x4.Proofs.InverseTripleSurplus
open Pigeonhole Algebra CharacterRows CharacterIntersection InverseLeaf

private def bad (size : F → Nat) : List F := (finList 16).filter (fun f => decide (32 < size f))

private theorem indicator {α : Type} (xs : List α) (p : α → Bool) :
    sumList (fun x => if p x then 1 else 0) xs = (xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [sumList_cons,ih,h,Nat.add_comm]

theorem active_budget (size : F → Nat) (hp : ∀ f, 0 < f.val → 32 ≤ size f) :
    480 + (bad size).length ≤ sumList size (finList 16) := by
  have h := sumList_le (fun f : F => (if f.val=0 then 0 else 32) +
        (if decide (32 < size f) then 1 else 0)) size (finList 16) (by
    intro f _
    by_cases z : f.val=0
    · by_cases h : 32 < size f <;> simp [z,h] <;> omega
    · have l := hp f (by omega)
      by_cases h : 32 < size f <;> simp [z,h] <;> omega)
  have base : sumList (fun f : F => if f.val=0 then 0 else 32) (finList 16) = 480 := by decide
  rw [sumList_add, base, indicator] at h
  exact h

private theorem pad (xs : List F) (hx : xs.length ≤ 3) :
    ∃ a b c : F, ∀ f ∈ xs, f ∈ [a,b,c] := by
  cases xs with
  | nil => exact ⟨0,0,0,by simp⟩
  | cons a xs =>
    cases xs with
    | nil => exact ⟨a,0,0,by simp⟩
    | cons b xs =>
      cases xs with
      | nil => exact ⟨a,b,0,by simp⟩
      | cons c xs =>
        cases xs with
        | nil => exact ⟨a,b,c,fun _ h =>h⟩
        | cons _ _ => simp at hx

private theorem forbidden (size : F → Nat) (hp : ∀ f, 0 < f.val → 32 ≤ size f)
    (hit : ∀ e : F, 0 < e.val → ∃ (t : F) (u v : LinVec), charBit e t = true ∧
      ∀ f : F, 0 < f.val → charBit f t = true → size f=32 →
        pairing v (applyForm (invForm f) u) = true)
    (a b c : F) (hsub : ∀ z ∈ bad size, z ∈ [a,b,c,xor3 a b c]) : False := by
  obtain ⟨e,he,ht⟩ := outside_plane a b c
  obtain ⟨t,u,v,het,hh⟩ := hit e he
  obtain ⟨f,g,h,hu,hxor⟩ := ht t het
  have good (x : F) (hx : x ∈ [f,g,h]) : pairing v (applyForm (invForm x) u) = true := by
    obtain ⟨hpos,hxt,hout⟩ := hu x hx
    apply hh x hpos hxt
    have hlow := hp x hpos
    apply Classical.byContradiction
    intro hne
    have hbad : x ∈ bad size := List.mem_filter.mpr
      ⟨mem_finList x,decide_eq_true (show 32<size x by omega)⟩
    exact hout (hsub x hbad)
  exact triple_contradiction _ _ _ u v hxor (good f (by simp)) (good g (by simp)) (good h (by simp))

private theorem four_bad (size : F → Nat) (hp : ∀ f, 0 < f.val → 32 ≤ size f)
    (hit : ∀ e : F, 0 < e.val → ∃ (t : F) (u v : LinVec), charBit e t = true ∧
      ∀ f : F, 0 < f.val → charBit f t = true → size f=32 →
        pairing v (applyForm (invForm f) u) = true) : 4 ≤ (bad size).length := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨a,b,c,hsub⟩ := pad (bad size) (by omega)
  apply forbidden size hp hit a b c
  intro x hx
  have hh := hsub x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hh ⊢
  rcases hh with h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))


private theorem point_eq_of_sum_le {β : Type} {p q : β → Nat} (xs : List β)
    (hle : ∀ x ∈ xs, p x ≤ q x) (hs : sumList q xs ≤ sumList p xs) :
    ∀ x ∈ xs, p x = q x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := hle a (by simp)
    have ht (x) (hx : x ∈ xs) := hle x (List.Mem.tail _ hx)
    have htail := sumList_le p q xs ht
    simp only [sumList_cons] at hs
    intro x hx
    rcases List.mem_cons.mp hx with h|h
    · subst x; omega
    · exact ih ht (by omega) x h


private theorem exactly_four (xs : List F) (h : xs.length=4) :
    ∃ a b c d, xs=[a,b,c,d] := by
  rcases xs with _|⟨a,xs⟩ <;> simp at h
  rcases xs with _|⟨b,xs⟩ <;> simp at h
  rcases xs with _|⟨c,xs⟩ <;> simp at h
  rcases xs with _|⟨d,xs⟩ <;> simp at h
  subst xs
  exact ⟨a,b,c,d,rfl⟩

/-- At budget 484, exactly four distinct characters have surplus one.
Parity forces that bad set to be an affine plane, already excluded by the
inverse-triple certificate. -/
theorem surplus_five (size : F → Nat) (hp : ∀ f, 0 < f.val → 32 ≤ size f)
    (hit : ∀ e : F, 0 < e.val → ∃ (t : F) (u v : LinVec), charBit e t = true ∧
      ∀ f : F, 0 < f.val → charBit f t = true → size f=32 →
        pairing v (applyForm (invForm f) u) = true)
    (even : sumList size (finList 16)=484 → ∀ t : F,
      (sumList (fun f => if charBit f t then size f else 0) (finList 16))%2=0) :
    485 ≤ sumList size (finList 16) := by
  apply Classical.byContradiction
  intro hn
  have hbudget := active_budget size hp
  have hbad := four_bad size hp hit
  have ht : sumList size (finList 16)=484 := by omega
  have hlen : (bad size).length=4 := by omega
  obtain ⟨a,b,c,d,hset⟩ := exactly_four _ hlen
  let base : F → Nat := fun f => if f.val=0 then 0 else 32
  let obs : F → Nat := fun f => if decide (32<size f) then 1 else 0
  have hs : ∀ f, size f = base f + obs f := by
    have hbase : sumList base (finList 16)=480 := by decide
    have hobs : sumList obs (finList 16)=(bad size).length := indicator _ _
    have sum : sumList (fun x => base x + obs x) (finList 16)=484 := by rw [sumList_add,hbase,hobs,hlen]
    intro f
    symm
    apply point_eq_of_sum_le (finList 16) (fun z _ => ?_) (by omega) f (mem_finList f)
    change (if z.val=0 then 0 else 32) + (if decide (32<size z) then 1 else 0) ≤ size z
    by_cases h : z.val=0
    · rw [if_pos h]
      by_cases h' : 32<size z <;> simp [h'] <;> omega
    · rw [if_neg h]
      have hh := hp z (by omega)
      by_cases h' : 32<size z <;> simp [h'] <;> omega
  have hobs (f : F) : obs f = (bad size).count f := by
    have nn : (finList 16).Nodup := by decide
    have nd : (bad size).Nodup := nn.filter _
    rw [nd.count]
    simp [obs,bad,mem_finList]
  have hdec (f : F) : size f = (if f.val=0 then 0 else 32) +
      (if f=a then 1 else 0) + (if f=b then 1 else 0) +
      (if f=c then 1 else 0) + (if f=d then 1 else 0) := by
    rw [hs,hobs,hset]
    simp only [base,List.count_cons,List.count_nil,beq_iff_eq]
    grind
  have heq := fourth_character a b c d size hdec (even ht)
  apply forbidden size hp hit a b c
  intro z hz
  simpa only [hset,heq] using hz

end Matmul4x4.Proofs.InverseTripleSurplus
end

section
namespace Matmul4x4.Proofs.FrequentCoverResult
open Pigeonhole Algebra CharacterCount CharacterRows FrequentLeafSurplus
open Classical

private theorem short : ShortEven := by
  intro ts hlen b
  have he := InverseTripleSurplus.hyperplane_even b [ts] (by simpa using hlen)
  simpa only [halfSum, sumList_cons, sumList_nil, Nat.add_zero] using he

/-- The original product list and every cover of all its endpoints satisfy the
five-unit surplus, when each nonzero character must see some degree-one endpoint. -/
theorem five (ws : List (LinVec × LinVec)) (ks freq : List LinVec)
    (hspan : ∀ i j : Fin 4, InSpan quadXorMod (ws.map (fun w => wedge w.1 w.2)) (cOut i j))
    (hk : ∀ w ∈ ws, w.1 ∈ ks ∧ w.2 ∈ ks) (nd : freq.Nodup)
    (hf : ∀ k ∈ freq, 4 ≤ (ws.filter (fun w => decide (w.1 = k ∨ w.2 = k))).length)
    (hp : Visible ws.length freq.length) : 485+5*freq.length ≤ 4*ks.length+8*ws.length :=
  frequent_cover_five short InverseTripleSurplus.surplus_five ws ks freq hspan hk nd hf hp

end Matmul4x4.Proofs.FrequentCoverResult
end
