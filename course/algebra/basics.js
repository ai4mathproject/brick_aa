import { algebraWorld } from './lesson.js';

const map = '{A B : Type} (f : A → B)';
const chain = '{A B C : Type} (f : A → B) (g : B → C)';

export const basicLevels = algebraWorld({
  id: 'algebra-functions',
  title: ['函数与原像', 'Functions and preimages'],
  description: [
    '用等式比较输入和输出，跟踪复合映射的原像，再证明双射的每条纤维恰有一个元素。',
    'Compare inputs and outputs, trace preimages through a composite, and show that each fiber of a bijection has exactly one element.',
  ],
  lessons: [
    {
      title: ['读一张函数值表', 'Read a function table'],
      intro: [
        '函数 f 的两条记录在「条件」里。目标问 f 在 2 处的值。点选「提交证据」积木，在参数列表中选出能证明目标的那条记录。',
        'The hypotheses give two entries of a function table. The goal asks for the value at 2. Choose the matching entry in the Provide evidence block.',
      ],
      hint: ['Lean 把 f(2) 写作 f 2。先比较等号左边的输入，再比较右边的输出。', 'Lean writes f(2) as f 2. Match both the input on the left and the output on the right.'],
      takeaway: ['exact 可以把条件中的一条证明原样交给 Lean。', 'The exact tactic finishes a goal by supplying evidence of precisely that statement.'],
      binders: '(f : Nat → Nat) (atTwo : f 2 = 7) (atThree : f 3 = 7)',
      goal: 'f 2 = 7', steps: ['exact atTwo'],
      options: { exact: ['atThree', 'atTwo.symm'] }, invalid: ['exact atThree'],
    },
    {
      title: ['把相同的编码代入解码器', 'Decode equal codes'],
      intro: [
        'encode 给每个输入编码，read 解码。已知 x 与 y 的编码相同，且 y 的编码能读回 y。证明读 x 的编码也得到 y。',
        'The functions encode and read encode and decode inputs. The codes of x and y agree, and decoding the code of y gives y. Determine what decoding the code of x gives.',
      ],
      hint: ['用改写积木把 encode x 换成 encode y，观察新目标与哪个条件一致。', 'Rewrite encode x to encode y inside read. Which hypothesis matches the new goal?'],
      takeaway: ['rw [same] 把等式从左向右用在目标内部。', 'The rewrite rw [same] replaces the left side of an equality by its right side inside the goal.'],
      binders: '{A B : Type} (encode : A → B) (read : B → A) (x y : A) (same : encode x = encode y) (hy : read (encode y) = y)',
      goal: 'read (encode x) = y', steps: ['rw [same]', 'exact hy'],
      options: { rw: ['← same'], exact: ['same', 'hy.symm'] }, invalid: ['exact hy'],
    },
    {
      title: ['能读回输入的编码是单射', 'A decoder makes an encoding injective'],
      intro: [
        '现在假设每个输入都能读回来。Function.Injective encode 表示编码相等时输入一定相等。引入任意两个输入和它们编码相等的证据。',
        'Assume decoding recovers every input. Function.Injective encode means that inputs with equal codes must agree. Introduce two inputs and evidence that their codes agree.',
      ],
      hint: ['用 recover x 的反方向把左边的 x 展开成 read (encode x)。随后就可以代入编码相等的条件。', 'Read recover x backwards to express x as read (encode x). Now the equality of the codes can be used.'],
      takeaway: ['一个函数有左逆就一定是单射。后面左乘消去律也使用这个思路。', 'A function with a left inverse is injective. Left cancellation in a group will use the same idea.'],
      binders: '{A B : Type} (encode : A → B) (read : B → A) (recover : ∀ x, read (encode x) = x)',
      goal: 'Function.Injective encode', steps: ['intro x y same', 'rw [← recover x]', 'rw [same]', 'exact recover y'],
      options: { rw: ['recover x', '← same'], exact: ['same', 'recover x'] },
      invalid: ['intro x y same\nexact same'],
    },
    {
      title: ['复合两次编码', 'Compose two injective encodings'],
      intro: [
        'f 和 g 都是单射，g ∘ f 先做 f 再做 g。已知两个输入经过两层编码后得到相同的结果，证明输入相同。',
        'Both f and g are injective. The composite g ∘ f applies f first and g second. Recover equality of the inputs from equality of their final codes.',
      ],
      hint: ['apply hf 把 x = y 这个目标换成 f x = f y。再用第二个单射，就会遇到手里的假设。', 'Applying hf changes the goal x = y to f x = f y. Applying the other injectivity hypothesis brings you to the equality you already have.'],
      takeaway: ['复合单射仍是单射。沿着证明的方向读，先从输出消去 g，再消去 f。', 'A composite of injective functions is injective. Reading the proof from the outputs back to the inputs cancels g and then f.'],
      binders: chain + ' (hf : Function.Injective f) (hg : Function.Injective g)',
      goal: 'Function.Injective (g ∘ f)', steps: ['intro x y h', 'apply hf', 'apply hg', 'exact h'],
      options: { exact: ['hf', 'hg', 'hf h'] }, invalid: ['intro x y h\nexact hf h'],
    },
    {
      title: ['给投影挑一个原像', 'Pick a preimage of a projection'],
      intro: [
        '一张卡由自然数和布尔标记组成。投影 first 只读卡上的自然数。对于任意指定的 n，请交出一张会被读成 n 的卡。',
        'A card consists of a natural number and a Boolean tag. The projection first reads its number. For every requested n, supply a card that reads as n.',
      ],
      hint: ['intro n 接收任意目标值。用 ⟨卡片, ?_⟩ 提交见证；剩余目标要求核对卡片的第一项。', 'Introduce the requested n. The pair ⟨card, ?_⟩ supplies a witness and leaves a goal checking its first entry.'],
      takeaway: ['Function.Surjective first 表示每个目标值都有原像。这里 true 和 false 都可以用作标记。', 'Function.Surjective first says that every target has a preimage. Either Boolean tag works for this projection.'],
      prelude: 'def first (card : Nat × Bool) : Nat := card.1',
      binders: '', goal: 'Function.Surjective first', steps: ['intro n', 'refine ⟨(n, true), ?_⟩', 'rfl'],
      options: { refine: ['⟨(n, false), ?_⟩', '⟨(n + 1, true), ?_⟩'] },
      invalid: ['intro n\nrefine ⟨(n + 1, true), ?_⟩\nrfl'],
    },
    {
      title: ['把原像往回追两步', 'Trace a preimage back two steps'],
      intro: [
        '给定两个满射 f 和 g。要给复合映射 g ∘ f 的输出 c 找原像，需要先回到中间的类型 B，再回到 A。',
        'Suppose f and g are surjective. To find a preimage of c under g ∘ f, first go back to the intermediate type B, then back to A.',
      ],
      hint: ['用 obtain ⟨b, hb⟩ := hg c 取出中间原像和 g b = c 的证明。接下来该向谁索取 b 的原像？', 'Use obtain ⟨b, hb⟩ := hg c to unpack the intermediate preimage and its equation g b = c. Which hypothesis can now supply a preimage of b?'],
      takeaway: ['复合满射仍是满射。构造见证时逆着箭头走，检验见证时顺着箭头计算。', 'A composite of surjections is surjective. Trace the arrows backwards to choose a witness and forwards to verify it.'],
      binders: chain + ' (hf : Function.Surjective f) (hg : Function.Surjective g)',
      goal: 'Function.Surjective (g ∘ f)',
      steps: ['intro c', 'obtain ⟨b, hb⟩ := hg c', 'obtain ⟨a, ha⟩ := hf b', 'refine ⟨a, ?_⟩', 'change g (f a) = c', 'rw [ha]', 'exact hb'],
      options: { obtain: ['⟨a, ha⟩ := hf c'], refine: ['⟨b, ?_⟩'], exact: ['ha', 'hb.symm'] },
      invalid: ['intro c\nobtain ⟨b, hb⟩ := hg c\nexact ⟨b, hb⟩'],
    },
    {
      title: ['单射的一条纤维有几个点？', 'How many points can an injective fiber contain?'],
      intro: [
        '输出 y 的原像合在一起称为 y 的纤维。已知 t 和 a 都在这条纤维里，且 f 是单射。证明 t = a。',
        'The preimages of a single output y form its fiber. Suppose both t and a belong to this fiber of an injective map f. Prove t = a.',
      ],
      hint: ['先使用单射，把目标转成 f t = f a。然后把两边都改写成 y。', 'Apply injectivity to reduce the goal to f t = f a. Rewrite both sides to the common value y.'],
      takeaway: ['单射保证每条纤维至多有一个点。可以在下一关调用刚证明的 samePreimage。', 'Injectivity gives at most one point in each fiber. The next level lets you reuse this proof as samePreimage.'],
      name: 'samePreimage', binders: map + ' (hf : Function.Injective f) {t a : A} {y : B} (ht : f t = y) (ha : f a = y)',
      goal: 't = a', steps: ['apply hf', 'rw [ht]', 'exact ha.symm'],
      options: { rw: ['ha', '← ht'], exact: ['ht', 'ha'] }, invalid: ['apply hf\nexact ht'],
    },
    {
      title: ['双射的每条纤维恰有一个点', 'Every fiber of a bijection has exactly one point'],
      intro: [
        '双射同时是满射和单射。对于任意输出 y，找出一个原像 a，再证明所有映到 y 的输入都等于 a。',
        'A bijection is both surjective and injective. For an arbitrary output y, find a preimage a and show that every input mapping to y equals a.',
      ],
      hint: ['从 onto 获取 a 和它的等式 ha。用它们填写存在命题的前两项；最后一项可以使用上一关的 samePreimage。', 'Use onto to obtain a and its equation ha. Fill the first two entries of the witness with them, then use samePreimage from the previous level for uniqueness.'],
      takeaway: ['满射提供存在性，单射提供唯一性。在「函数、纤维与商集」中，我们将把函数值相同的所有输入放入同一个等价类。', 'Surjectivity gives existence and injectivity gives uniqueness. In Functions, fibers and quotients, all inputs with the same image will form one equivalence class.'],
      binders: map + ' (inj : Function.Injective f) (onto : Function.Surjective f)',
      goal: '∀ y, ∃ a, f a = y ∧ ∀ t, f t = y → t = a',
      steps: ['intro y', 'obtain ⟨a, ha⟩ := onto y', 'refine ⟨a, ha, ?_⟩', 'intro t ht', 'exact samePreimage f inj ht ha'],
      options: { exact: ['ha', 'samePreimage f inj ha ht'], obtain: ['⟨t, ht⟩ := inj y'] },
      invalid: ['intro y\nobtain ⟨a, ha⟩ := onto y\nrefine ⟨a, ha, ?_⟩\nintro t ht\nexact ha'],
    },
  ],
});
