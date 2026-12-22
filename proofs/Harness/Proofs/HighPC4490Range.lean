import Harness.Proofs.HighPC4490Spec

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC4490

def moveStarts : List Nat :=
  [0x449a, 0x44b7, 0x44c8, 0x44d3, 0x44d6, 0x44e9, 0x44f0, 0x44f4, 0x451f, 0x4532, 0x455a,
   0x4572, 0x4575, 0x45a8, 0x45d4, 0x45e7, 0x45f4, 0x4602, 0x4604, 0x4606, 0x460a, 0x4624,
   0x465a, 0x4662, 0x4673, 0x4680, 0x4684, 0x46b1, 0x46ba, 0x46bc, 0x46c6, 0x46cc, 0x46df,
   0x46e4, 0x46e6, 0x46e8, 0x46ec, 0x46ff]

def aluStarts : List Nat :=
  [0x4497, 0x44a6, 0x44a9, 0x44ad, 0x44d0, 0x4504, 0x4508, 0x451c, 0x4528, 0x452f, 0x4557,
   0x4569, 0x457c, 0x4586, 0x458d, 0x45d7, 0x4635, 0x463d, 0x464f, 0x465e, 0x467a, 0x468f,
   0x469b, 0x46a4, 0x46a8, 0x46cf]

def logicStarts : List Nat :=
  [0x4491, 0x44a2, 0x44e2, 0x44e6, 0x44fc, 0x454c, 0x458b, 0x459c, 0x459e, 0x45af, 0x45d1,
   0x45fa, 0x4611, 0x4656, 0x4669, 0x466c, 0x4697, 0x46af, 0x46f3, 0x4706]

def condStarts : List Nat :=
  [0x4590, 0x45a1]

def jumpStarts : List Nat :=
  [0x44a4, 0x44b1, 0x44be, 0x44e4, 0x44fe, 0x450f, 0x4511, 0x451a, 0x4526, 0x452b, 0x452d,
   0x4539, 0x4550, 0x4555, 0x456c, 0x457f, 0x4589, 0x4593, 0x45b1, 0x45b3, 0x45c9, 0x45cf,
   0x45fc, 0x4619, 0x462f, 0x4643, 0x4654, 0x4658, 0x4699, 0x46ab, 0x46ad, 0x46f9, 0x4708,
   0x470e]

def stackStarts : List Nat :=
  [0x45db, 0x45dc, 0x45de, 0x45e0, 0x45e2, 0x45e4, 0x45e6, 0x45ea, 0x45ec, 0x45ee, 0x45f0,
   0x45f2, 0x45f3, 0x46d3, 0x46d4, 0x46d6, 0x46d8, 0x46da, 0x46dc, 0x46de, 0x46e2, 0x46e3]

def callStarts : List Nat :=
  [0x449d, 0x44dd, 0x44f7, 0x4638, 0x4692]

def retStarts : List Nat :=
  [0x45e5, 0x46dd]

def wordStarts : List Nat :=
  [0x44c4, 0x453f, 0x4548, 0x4561, 0x456e, 0x45a4, 0x45b5, 0x45b9, 0x45c2]

def loadStarts : List Nat :=
  [0x4493, 0x44cc, 0x4565, 0x4579, 0x4581, 0x4595, 0x459a, 0x45bd, 0x461f, 0x4649, 0x466f,
   0x467d, 0x468b, 0x469e, 0x46fb]

def storeStarts : List Nat :=
  [0x4543, 0x46b4, 0x46c3]

def readStarts : List Nat :=
  [0x44b3, 0x4516, 0x4552, 0x45c6, 0x4614, 0x462b, 0x46f5, 0x470a]

def Checked (r : KernelRun) (t : Nat) : List Nat → Prop
  | [] => True
  | i :: xs => ExecutesSite r t i ∧ Checked r t xs

variable {r : KernelRun} {t i : Nat}

theorem Checked.get {xs : List Nat} (h : Checked r t xs) (hi : i ∈ xs) :
    ExecutesSite r t i := by
  induction xs with
  | nil => cases hi
  | cons a xs ih =>
    rw [Checked] at h
    rcases List.mem_cons.mp hi with rfl | rest
    · exact h.1
    · exact ih h.2 rest

structure Starts (r : KernelRun) (t : Nat) : Prop where
  move : Checked r t moveStarts
  alu : Checked r t aluStarts
  logic : Checked r t logicStarts
  cond : Checked r t condStarts
  jump : Checked r t jumpStarts
  stack : Checked r t stackStarts
  call : Checked r t callStarts
  ret : Checked r t retStarts
  word : Checked r t wordStarts
  load : Checked r t loadStarts
  store : Checked r t storeStarts
  read : Checked r t readStarts

private def starts : List Nat :=
  moveStarts ++ aluStarts ++ logicStarts ++ condStarts ++
  jumpStarts ++ stackStarts ++ callStarts ++ retStarts ++
  wordStarts ++ loadStarts ++ storeStarts ++ readStarts

private theorem covered :
    ∀ d : Fin (0x4710 - 0x4490),
      siteLength (0x4490 + d.val) = 0 ∨ 0x4490 + d.val ∈ starts := by
  decide +kernel

theorem Starts.range (h : Starts r t) : SiteRange r t 0x4490 0x4710 := by
  intro i lo hi j s u bytes input
  have casesAt := covered ⟨i - 0x4490, by omega⟩
  change siteLength (0x4490 + (i - 0x4490)) = 0 ∨ 0x4490 + (i - 0x4490) ∈ starts at casesAt
  rw [Nat.add_sub_of_le lo] at casesAt
  rcases casesAt with zero | mem
  · rw [input.size] at zero
    exact False.elim ((Nat.ne_of_gt input.positive) zero)
  simp only [starts, List.mem_append, or_assoc] at mem
  rcases mem with m | m | m | m | m | m | m | m | m | m | m | m
  · exact h.move.get m input
  · exact h.alu.get m input
  · exact h.logic.get m input
  · exact h.cond.get m input
  · exact h.jump.get m input
  · exact h.stack.get m input
  · exact h.call.get m input
  · exact h.ret.get m input
  · exact h.word.get m input
  · exact h.load.get m input
  · exact h.store.get m input
  · exact h.read.get m input

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighPC4490
