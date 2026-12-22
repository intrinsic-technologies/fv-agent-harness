import Harness.Proofs.ServiceLaunchIdentity
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Launch.Machine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

open Kernel.Spec.Elf

abbrev srcAddr : Word := 0x103ef0000
abbrev dstAddr : Word := 0x100de79a4
abbrev srcEnd : Nat := 0x103ef1000

def Contains (mem : σ) (x : Word) (n : Nat) (f : Nat → UInt8) : Prop :=
  ∀ i, i < n → PhysicalMemory.read mem (bump x i) = some (f i)

variable [DataModel σ] {p : ByteArray} {i j n k lo hi : Nat} {vs : List Word} {x : Word}

theorem Source.move (page : Source s srcAddr p) (ch : Binary.Change s t lo hi)
    (off : hi ≤ srcAddr.toNat ∨ srcEnd ≤ lo) : Source t srcAddr p := by
  refine ⟨fun i h => ch.read (page.read i h),?_⟩
  intro i hi'
  rw [← page.value i hi']
  apply memLoad_congr
  intro r hr
  have z : r < 1 := hr
  have addr : (bump srcAddr i).toNat = srcAddr.toNat + i := by
    rw [bump,BitVec.toNat_add_of_lt] <;>
      simp only [show srcAddr.toNat = 0x103ef0000 by rfl,BitVec.toNat_ofNat] <;> omega
  have zero : r = 0 := by omega
  rw [zero,BitVec.add_zero,memByte,memByte,ch.other]
  change hi ≤ 0x103ef0000 ∨ 0x103ef1000 ≤ lo at off
  change (bump srcAddr i).toNat = 0x103ef0000 + i at addr
  omega

theorem series (f : Nat → UInt8) (P : Nat → X86.State σ → Prop)
    (space : WritableRange s x n) (initial : P 0 s)
    (step : ∀ i, i < n → ∀ a, P i a → Binary.Change s a x.toNat (x.toNat+i) →
      WritableRange a x n → ∃ b, StartupByte a b (bump x i) (f i) ∧ P (i+1) b) :
    ∃ t, StartupPath s t ∧ P n t ∧ Binary.Change s t x.toNat (x.toNat+n) ∧
      Contains t.external x n f := by
  suffices ∀ k, k ≤ n → ∃ t, StartupPath s t ∧ P k t ∧
      Binary.Change s t x.toNat (x.toNat+k) ∧ Contains t.external x k f from
    this n (Nat.le_refl _)
  intro k
  induction k with
  | zero => exact fun _ => ⟨s,.nil _,initial,.still rfl,fun i h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    intro lt
    obtain ⟨a,path,now,ch,mem⟩ := ih (Nat.le_of_succ_le lt)
    obtain ⟨b,w,next⟩ := step k lt a now ch (space.move ch)
    have offset := space.address lt
    refine ⟨b,path.join w.path,next,(ch.expand (Nat.le_refl _) (by omega)).then
      (w.ch.expand (by omega) (by omega)),?_⟩
    intro i hi
    by_cases last : i = k
    · subst i; exact w.value
    rw [w.ch.other]
    · exact mem i (by omega)
    · left; rw [space.address (by omega)]; omega

structure MacState (origin : X86.State σ) (p : ByteArray) (n : Nat) (vs : List Word)
    (i : Nat) (s : X86.State σ) : Prop where
  pos : Frame s (loopAt 0x1910 0x1928 6 i) n vs
  keep : Keep origin s [7,1,8]
  idx : gpr s 7 = BitVec.ofNat 64 i
  acc : octet s 1 = (orBytes p 1056 i).toBitVec

variable [Separate σ]

theorem macStep (inv : MacState origin p n vs i s) (lt : i < 6)
    (src : gpr origin 6 = srcAddr) (dst : gpr origin 2 = dstAddr)
    (page : Source s srcAddr p) (space : WritableRange s dstAddr 6)
    (away : srcEnd ≤ (stackPtr origin).toNat) :
    ∃ t, StartupByte s t (bump dstAddr i) (baByte p (1056+i)) ∧
      MacState origin p n vs (i+1) t := by
  have pos := inv.pos
  rw [loopAt,ite_eq_right (Nat.ne_of_lt lt)] at pos
  have ea : gpr s 6 + (gpr s 7 <<< 0) + 0x420 = bump srcAddr (1056+i) := by
    rw [inv.keep 6 (by decide),src,inv.idx]; exact indexed _ _ 1056
  obtain ⟨a,ha,ga⟩ := at1910 (beginCursor (pos.site consumePin))
    (by rw [ea]; exact page.read _ (by omega))
  rw [ea,page.value _ (by omega)] at ga
  have addr : gpr a 2 + (gpr a 7 <<< 0) + 0 = bump dstAddr i := by
    rw [ga,BitVec.shiftLeft_zero,show (0 : Word) = 0#64 by rfl,BitVec.add_zero]
    change gpr s 2 + gpr s 7 = _
    rw [inv.keep 2 (by decide),dst,inv.idx]; rfl
  have val : octet a 8 = (baByte p (1056+i)).toBitVec := by
    simp +decide only [octet,ga,setReg,↓reduceIte,narrow]
  have sp : stackPtr a = stackPtr s := by change gpr a 4 = _; rw [ga]; rfl
  have room := space.move (Binary.Change.still (lo := 0) (hi := 0) ha.mem)
  obtain ⟨b,w⟩ := at1918 ha.toSite (by rw [addr]; exact room.bytes _ lt)
  rw [addr,val] at w
  have q := (pos.advance ha sp).afterByte w.toPutByte room lt (by decide)
    (.inl (by rw [sp,show stackPtr s = stackPtr origin from inv.keep 4 (by decide)]
              exact Nat.le_trans (by decide) away))
  obtain ⟨c,hc,gc⟩ := at191c (beginCursor (q.site consumePin))
  obtain ⟨d,hd,gd⟩ := at191f hc
  obtain ⟨e,he,ge,f⟩ := at1922 hd
  obtain ⟨t,ht,gt⟩ := at1926 he
  have next : gpr d 7 = BitVec.ofNat 64 (i+1) := by
    rw [gd,gc,w.regs,ga]
    change gpr s 7 + 1 = _
    rw [inv.idx]; exact (BitVec.ofNat_add _ _).symm
  rw [f,next,show (6 : Word) = BitVec.ofNat 64 6 by rfl,branchAt 0x1910 0x1928 6 _ lt (by decide)] at ht
  refine ⟨t,writtenByte ha w ht rfl (by rw [room.address lt]; exact Nat.le_trans (by decide) (Nat.le_add_right _ _)),⟨q.advance ht (by
    change gpr t 4 = _; rw [gt,ge,gd,gc]; rfl),?_,by rw [gt,ge]; exact next,?_⟩⟩
  · intro j hj
    have same := inv.keep j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
    rw [gt,ge,gd,gc,w.regs,ga]
    simp only [setReg,hj.1,hj.2.1,hj.2.2,ite_false,same]
  · have acc : (gpr s 1).setWidth 8 = _ := inv.acc
    simp +decide only [octet,gt,ge,gd,gc,w.regs,ga,setReg,↓reduceIte,narrow,acc,
      orBytes,UInt8.toBitVec_or]

theorem macLoop (h : Frame s 0x1910 n vs) (src : gpr s 6 = srcAddr) (dst : gpr s 2 = dstAddr)
    (page : Source s srcAddr p) (space : WritableRange s dstAddr 6)
    (away : srcEnd ≤ (stackPtr s).toNat) (idx : gpr s 7 = 0) (init : octet s 1 = 0) :
    ∃ t, StartupPath s t ∧ MacState s p n vs 6 t ∧
      Binary.Change s t dstAddr.toNat (dstAddr.toNat+6) ∧
      Contains t.external dstAddr 6 (fun i => baByte p (1056+i)) := by
  refine series _ (MacState s p n vs) space ⟨h,fun _ _ => rfl,idx,init⟩ ?_
  intro i lt a inv ch room
  refine macStep inv lt src dst (page.move ch (.inl ?_)) room away
  exact Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt lt) _) (by decide)

end JobChannel.HTTPS.Agent.ServiceElf.Launch.Machine
