import {algebraWorld} from './lesson.js';
import {homPrelude} from './theory.js';
import {homResults} from './quotients.js';
import {cancellationTheory,reducedGroupTheory} from './free-word-theory.js';

const chapter={id:'algebra-free-word', title:['自由群与约化词','Free groups and reduced words'],
  description:['在生成元及其逆组成的词上做消去，把生成元的赋值延拓为唯一同态。','Cancel letters in words and extend generator assignments uniquely to homomorphisms.']};
const moves=algebraWorld({...chapter,prelude:cancellationTheory,lessons:[
  {
    title:['选一个字母撤销最后一步','Choose a cancelling letter'],
    intro:['在自由群中用字母记录动作。pos a 是生成元 a，neg a 是它的逆。pushLetter 把字母放到左端；若它与原来的首字母互逆，两者一起消去。aPos 与 bPos 是两个正字母，aInv 与 bInv 是各自的逆。选一个字母，使只含 aPos 的词变空。','A positive letter denotes a generator and a negative letter its inverse. Push a letter onto the left of the word. An adjacent inverse pair cancels. The positive letters are aPos and bPos; their inverses are aInv and bInv. Empty the one-letter word shown.'],
    hint:['同一生成元、相反的符号才会消去。','Cancellation needs the same generator with opposite signs.'],
    takeaway:['空词表示什么动作都不做。', 'The empty word represents the identity.'],
    binders:'',goal:'∃ x : Letter Symbol2, pushLetter x [aPos] = []',
    steps:['use aInv','rfl'],invalid:['use bInv\nrfl'],
  },
  {
    title:['从内向外消去','Cancel from the inside out'],
    intro:['从任意约化词 s 开始，在它左边写下 x y y⁻¹ x⁻¹。找出两对可以相继消去的字母，并证明最终仍得到 s。','Begin with any reduced tail s and put x y y⁻¹ x⁻¹ on its left. Identify two consecutive cancellations and recover the original tail.'],
    hint:['先用 pushCancel 消去 y 与 y⁻¹。此时较短的尾部仍然约化，再消去 x 与 x⁻¹。','First use pushCancel for y and its inverse. The shorter tail is still reduced, so cancel x with its inverse next.'],
    takeaway:['一次消去可以让一对原来不相邻的互逆字母变得相邻。','A cancellation can bring another inverse pair together.'],
    binders:'{A : Type} [DecidableEq A] (x y : Letter A) (s : List (Letter A)) (hs : Reduced s)',
    goal:'readWord [x,y,flipLetter y,flipLetter x] s = s',
    steps:['change pushLetter x (pushLetter y (pushLetter (flipLetter y) (pushLetter (flipLetter x) s))) = s',
      'rw [pushCancel y (pushReduced (flipLetter x) hs)]','exact pushCancel x hs'],
    options:{exact:['pushCancel y hs']},invalid:['exact pushCancel x hs'],
  },
  {
    title:['逆词先撤销哪个动作？','Which move comes first in the inverse word?'],
    intro:['对两个字母的词 a b，先撤销最后一步，再撤销第一步。给出逆词的两个字母。','To undo the two-letter word a b, undo its last letter first. Supply both letters of the inverse word.'],
    hint:['reverse 改变顺序，flipLetter 改变符号。','Reversal changes the order; flipLetter changes the sign.'],
    takeaway:['乘积的逆倒序出现，这条群论公式在词的写法上也看得见。','The reversed order in the inverse-of-a-product law is visible on words.'],
    binders:'',goal:'∃ x y : Letter Symbol2, inverseWord [aPos,bPos] = [x,y]',
    steps:['use bInv','use aInv','rfl'],invalid:['use aInv\nuse bInv\nrfl'],
  },
]});
const ctx='{A K : Type} [DecidableEq A] [Group K] (f : A → K)';
const properties=algebraWorld({...chapter,prelude:homPrelude,uses:homResults.filter(f=>f.name!=='kernelFiber'),afterUses:reducedGroupTheory,lessons:[
  {
    number:4,name:'normalWordsUnique',title:['约化后的代表是否唯一？','Are reduced representatives unique?'],
    intro:['约化词没有相邻的逆字母。这里自由群的元素是满足这个性质的词，群乘法是拼接后约化。如果两个已经约化的词表示同一元素，证明它们原本就逐字相同。','A reduced word has no adjacent inverse pair. Our group elements are reduced lists, with concatenation followed by reduction as multiplication. Show that two reduced lists denoting the same element already agree letter for letter.'],
    hint:['取出底层列表的等式，再用 readEmpty：已经约化的词保持原样。','Take the equality of underlying lists, then use readEmpty on each reduced word.'],
    takeaway:['约化词给出了比较自由群元素的标准形。','Reduced words give a normal form for equality.'],
    binders:'{A : Type} [DecidableEq A] (u v : List (Letter A)) (hu : Reduced u) (hv : Reduced v) (eq : normalizeWord u = normalizeWord v)',
    goal:'u = v',steps:['have e := congrArg Subtype.val eq','change readWord u [] = readWord v [] at e','rw [readEmpty u hu, readEmpty v hv] at e','exact e'],
    invalid:['exact eq'],
  },
  {
    number:5,title:['换位子有没有消掉？','Does the commutator disappear?'],
    intro:['在两个自由生成元 a、b 上比较 a b a⁻¹ b⁻¹ 和空词。两个互逆字母之间隔着另一个生成元时，不能把它们移过来。','Compare a b a⁻¹ b⁻¹ with the empty word on two free generators. Inverse letters separated by the other generator cannot be moved together.'],
    hint:['假设两个群元素相等，取出它们的列表长度并分别计算。','Assume equality, compare the lengths of the underlying lists, and compute them.'],
    takeaway:['换位子保留四个字母，因而这两个自由生成元不交换。','The four-letter commutator survives, so these two free generators do not commute.'],
    binders:'',goal:'normalizeWord commutatorLetters ≠ 1',steps:['intro e','have len := congrArg (fun w : FreeWords Symbol2 => w.val.length) e',
      'change (4 : Nat) = 0 at len','exact Nat.succ_ne_zero 3 len'],invalid:['rfl'],
  },
  {
    number:6,name:'freeEvalMul',title:['为什么可以在约化词上取值？','Evaluate products of reduced words'],
    intro:['为每个正字母指定群 K 的一个像，负字母取相应的逆。valuePush 已经核验每次消去都保持值；wordActionValue 把它推广到整串字母。用这一结论检验 evaluate 是同态。','Assign values in K to positive letters and inverse values to negative letters. valuePush checks one cancellation and wordActionValue repeats it along a word. Use this result to verify multiplicativity of evaluate.'],
    hint:['打开两个输入，把乘积写成列表上的 readWord。','Introduce the inputs and express their product using readWord on the underlying lists.'],
    takeaway:['生成元可以任意赋值，因为每次约化都只使用目标群中成立的逆元律。','Generator values can be arbitrary because each reduction uses a valid inverse law in the target.'],
    binders:ctx,goal:'PreservesMul (evaluate f)',steps:['intro u v','change wordValue f (readWord u.val v.val) = wordValue f u.val * wordValue f v.val','exact wordActionValue f u.val v.val'],invalid:['intro u v\nrfl'],
  },
  {
    number:7,name:'freeEvalGen',title:['核对生成元的像','Check the generator assignment'],
    intro:['把只有一个正字母的词送入 K。展开后表达式里还会有一个单位元。','Evaluate a single positive letter in K. An identity factor remains after unfolding.'],
    hint:['空表的值是 1。','The empty list evaluates to 1.'],
    takeaway:['刚构造的同态确实延拓了给定函数 f。','The homomorphism extends the given function f.'],
    binders:ctx+' (a : A)',goal:'evaluate f (freeGen a) = f a',steps:['change f a * 1 = f a','exact mul_one (f a)'],invalid:['exact one_mul (f a)'],
  },
  {
    number:8,name:'valueOnLetter',title:['负字母的像也能任选吗？','Are negative letters a second free choice?'],
    intro:['F 是另一个延拓 f 的同态。分别处理正字母和负字母，解释为什么只指定正字母已经足够。','Suppose F is another homomorphism extending f. Treat the two signs separately to see why specifying the positives suffices.'],
    hint:['正字母用题给的取值公式，负字母用同态保逆。','Use the assignment on positives and preservation of inverses on negatives.'],
    takeaway:['给定生成元的像，逆生成元的像也被确定。','The generator images force the images of inverse generators.'],
    binders:ctx+' (F : FreeWords A → K) (mul : PreservesMul F) (gen : ∀ a, F (freeGen a) = f a) (l : Letter A)',
    goal:'F (normalizeWord [l]) = letterValue f l',steps:['cases l','rename_i a','exact gen a','rename_i a','rw [negativeGen, homInverse F mul, gen]','rfl'],
    invalid:['cases l\nrename_i a\nexact gen a'],
  },
  {
    number:9,name:'forcedWordValue',title:['对词长归纳，证明延拓唯一','Induct on words to force every value'],
    intro:['先处理空词，再把第一个字母和词尾分开。由同态性质及上一关，把两个部分的像相乘。','Start at the empty word. For a nonempty word, split off the first letter. Combine the forced values using multiplicativity.'],
    hint:['用 List.rec。空词用 homUnit；非空情形先用 generatorCons，再用归纳假设。','Apply List.rec. Use homUnit for the empty word, generatorCons and the induction hypothesis for the step.'],
    takeaway:['空词和添加一个字母的规则已经确定每个词的像。','The empty word and the rule for adjoining a letter determine all images.'],
    binders:ctx+' (F : FreeWords A → K) (mul : PreservesMul F) (gen : ∀ a, F (freeGen a) = f a)',
    goal:'∀ w : List (Letter A), F (normalizeWord w) = wordValue f w',
    steps:['apply List.rec','exact homUnit F mul','intro l w ih','rw [generatorCons, mul]','rw [valueOnLetter f F mul gen, ih]','rfl'],invalid:['intro w\nrfl'],
  },
  {
    number:10,title:['自由群的泛性质','The universal property of the free group'],
    intro:['为生成元指定任意值 f。选出一个延拓它的同态，并证明另一份满足同样条件的延拓在每个约化词上都与它相同。','Given any assignment f, choose a homomorphism extending it. Show that any other extension agrees with it on every reduced word.'],
    hint:['选 evaluate f。唯一性用函数外延性与 forcedWordValue，然后把约化词还原为它自己。','Choose evaluate f. For uniqueness use function extensionality and forcedWordValue, then normalize a reduced word back to itself.'],
    takeaway:['从生成元集到任意群的每个函数都唯一延拓为自由群同态。二面体群另有定义关系，赋值还必须尊重那些关系。','Every assignment into a group extends uniquely from the free generators. A dihedral presentation imposes additional relations on such assignments.'],
    binders:ctx,goal:'∃ E : FreeWords A → K, PreservesMul E ∧ (∀ a, E (freeGen a) = f a) ∧ ∀ F : FreeWords A → K, PreservesMul F → (∀ a, F (freeGen a) = f a) → F = E',
    steps:['use evaluate f','constructor','exact freeEvalMul f','constructor','exact freeEvalGen f','intro F mul gen','funext x','have h := forcedWordValue f F mul gen x.val','have same : normalizeWord x.val = x := Subtype.ext (readEmpty x.val x.property)','rw [same] at h','exact h'],invalid:['use evaluate f\nconstructor\nexact freeEvalMul f'],
  },
]});
export const freeWordLevels=[...moves,...properties];
