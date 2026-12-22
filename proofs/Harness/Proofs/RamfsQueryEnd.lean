import Harness.Proofs.RamfsQueryCopy
import Harness.Proofs.CopyBridge
import Harness.Proofs.CopyFault
import Harness.Proofs.RamfsQuerySpec

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
namespace RamfsPath
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open Channel
variable {r : KernelRun} {k l : Nat} {root ret sp p q a : Word} {P : Word → Prop}
open Code
namespace Spec
variable {s t u : View} {m m' : Ram} {i n : Nat} {x y : Word}

private theorem Steps.refl (P : Word → Prop) (s : View) : Steps P s s :=
  ⟨fun _ h a z => ⟨_,h,z,.refl,a⟩⟩

private theorem Steps.trans (f : Steps P s t) (g : Steps P t u) : Steps P s u := by
  constructor
  intro r k root o h a z
  obtain ⟨l,b⟩ := f.run o h a z
  obtain ⟨j,d⟩ := g.run o b.reach b.map b.model
  exact ⟨j,d.reach,d.model,b.flow.trans d.flow,d.map⟩

private theorem Steps.next (f : Steps P s t) (ins : Site) (e : t.pc = ins.pc)
    (g : ins.guard t (locked P)) : Steps P s (ins.step t) := by
  constructor
  intro r k root o h a z
  obtain ⟨l,b⟩ := f.run o h a z
  exact ⟨_,b.next o ins e g⟩

private theorem Steps.weaken {Q : Word → Prop} (f : Steps P s t)
    (w : ∀ z, P z → Q z) : Steps Q s t := by
  constructor
  intro r k root o h a z
  obtain ⟨l,b⟩ := f.run o h a z
  exact ⟨l,b.reach,b.model,b.flow.allow w,b.map⟩

private theorem Live.area {lo hi : Nat} (b : Live m lo hi) (l : 4096 ≤ lo)
    (h : hi ≤ 0x1600000) (lb : lo ≤ x.toNat) (ub : x.toNat + n ≤ hi) :
    LowArea m x n := by
  refine ⟨⟨by omega, Nat.le_trans (by omega : x.toNat + n ≤ 0x1600000) (by decide),?_⟩,by omega⟩
  intro j hj
  have := Pipes.small_add (a := x) (i := j) (by omega)
  exact b _ (by omega) (by omega)

private theorem Live.store {lo hi : Nat} {b : BitVec n} (a : Live m lo hi) :
    Live (memStore m x b) lo hi :=
  fun z l h => memStore_isSome m x b z (a z l h)

private theorem Data.store {b : BitVec n} (a : Data m) : Data (memStore m x b) := Live.store a

private theorem Data.rd (b : Data m) (e : s.ram = m)
    (l : 0x20d210 ≤ x.toNat) (h : x.toNat + n ≤ 0x62a980) :
    Readable s x n := areaRead (Live.area b (by decide) (by decide) l h) e

private theorem lowByte (v : BitVec 8) (w : Word) : (mergeGPR 8 v w).setWidth 8 = v := by
  have h := X86Proofs.Refine.setWidth_mergeGPR (k := 8) (n := 8) v w (by decide) (by decide)
  rwa [BitVec.setWidth_eq] at h

private theorem trimByte (v : Byte) :
    ((v.setWidth 32).setWidth 64).setWidth 8 = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := v.isLt
  omega

private theorem readChar (b : Data m) (e : s.ram = m) (ok : NameArea x) (l : i ≤ 60) :
    Readable s (x + num i) 1 := by
  have hi := ok.2
  have lo := ok.1
  have a : (x + num i).toNat = x.toNat + i := Pipes.small_add (by omega)
  exact b.rd e (by omega) (by omega)

private theorem kstep {s : View} {i : Nat} (pc : s.pc = 0x207030) (b : Data s.ram)
    (hx : NameArea (s.g 7)) (hy : NameArea (s.g 6))
    (term : Terminated s.ram (s.g 6) n)
    (idx : s.g 1 = num i) (ax : s.g 0 = 0) (le : i ≤ n) (P : Word → Prop) :
    ∃ t, Steps P s t ∧ t.ram = s.ram ∧ (∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → t.g j = s.g j) ∧
      t.g 0 = 0 ∧ ((t.pc = 0x207048 ∧ Same s.ram (s.g 7) (s.g 6) i n) ∨
        (t.pc = 0x207046 ∧ ¬ Same s.ram (s.g 7) (s.g 6) i n)) := by
  have fit := term.fit
  have a := Steps.refl P s
  have addr (w : Word) : w + (s.g 1 <<< 0) + 0 = w + num i := by rw [idx]; simp
  have b1 := a.next i207030 pc (by
    change Readable _ (s.g 7 + (s.g 1 <<< 0) + 0) 1
    rw [addr]
    exact readChar b rfl hx (by omega))
  have b2 := b1.next i207034 rfl (by
    change Readable _ (s.g 6 + (s.g 1 <<< 0) + 0) 1
    rw [addr]
    exact readChar b rfl hy (by omega))
  have b3 := b2.next i207037 rfl rfl
  have br : (i207037.step (i207034.step (i207030.step s))).pc =
      (if atByte s.ram (s.g 7) i = atByte s.ram (s.g 6) i then 0x207039 else 0x207046) := by
    change (if !(condHolds 4 (cmpSpec
      (((memLoad s.ram (s.g 7 + (s.g 1 <<< 0) + 0) 8).setWidth 32).setWidth 64 |>.setWidth 8)
      (memLoad s.ram (s.g 6 + (s.g 1 <<< 0) + 0) 8))) then _ else _) = _
    rw [addr,addr,trimByte,condHolds_4,cmpSpec_ZF]
    simp [atByte] <;> rfl
  by_cases eq : atByte s.ram (s.g 7) i = atByte s.ram (s.g 6) i
  case neg =>
    exact ⟨_,b3,rfl,fun j _ _ h => show put s.g 2 _ j = _ from ite_eq_right h,ax,
      .inr ⟨br.trans (ite_eq_right eq),fun z => eq (z i (Nat.le_refl _) le)⟩⟩
  have b4 := b3.next i207039 (br.trans (ite_eq_left eq)) trivial
  have b5 := b4.next i20703b rfl rfl
  have br2 : (i20703b.step (i207039.step (i207037.step (i207034.step (i207030.step s))))).pc =
      (if atByte s.ram (s.g 6) i = 0 then 0x207048 else 0x20703d) := by
    let v := memLoad s.ram (s.g 7 + (s.g 1 <<< 0) + 0) 8
    change (if ((((v.setWidth 32).setWidth 64).setWidth 8 &&&
      ((v.setWidth 32).setWidth 64).setWidth 8) == 0) then _ else _) = _
    unfold v
    rw [trimByte,addr]
    rw [← eq]
    simp [atByte] <;> rfl
  by_cases endAt : i = n
  · subst i
    refine ⟨_,b5,rfl,fun j _ _ h => show put s.g 2 _ j = _ from ite_eq_right h,ax,
      .inl ⟨br2.trans (ite_eq_left term.nul),?_⟩⟩
    intro j l h
    rwa [show j = n by omega]
  have b6 := b5.next i20703d (br2.trans (ite_eq_right (term.nz _ (by omega)))) trivial
  have b7 := b6.next i207040 rfl trivial
  have b8 := b7.next i207044 rfl rfl
  have ni : s.g 1 + 1 = num (i+1) := by rw [idx,num_inc]
  have npc : (if !(condHolds 4 (cmpSpec (s.g 1 + 1) 0x40#64))
      then 0x207030#64 else 0x207046#64) = 0x207030 := by
    rw [ni,condHolds_4,cmpSpec_ZF]
    have ne : num (i+1) ≠ 0x40 := by
      intro bad
      have e := congrArg BitVec.toNat bad
      rw [num_small (by omega)] at e
      change i+1 = 64 at e
      omega
    simp
    exact ne
  obtain ⟨t,z,mem,regs,out,ans⟩ := kstep (s := i207044.step (i207040.step
    (i20703d.step (i20703b.step (i207039.step (i207037.step (i207034.step
    (i207030.step s)))))))) npc b hx hy term ni ax (by omega) P
  refine ⟨t,b8.trans z,mem,?_,out,?_⟩
  · intro j h0 h1 h2
    rw [regs j h0 h1 h2]
    change put (put s.g 2 _) 1 _ j = _
    rw [put,ite_eq_right h1,put,ite_eq_right h2]
  · rcases ans with ⟨h,v⟩|⟨h,v⟩
    · refine .inl ⟨h,?_⟩
      intro j low high
      by_cases e : i = j
      · exact e ▸ eq
      exact v j (by omega) high
    · exact .inr ⟨h,fun f => v (fun j l h => f j (by omega) h)⟩
termination_by n - i

private theorem Workspace.store {b : BitVec n} (h : Workspace m sp) :
    Workspace (memStore m x b) sp := ⟨h.data.store,h.low,h.high,h.stack.store⟩

private theorem Workspace.cell (h : Workspace m sp)
    (l : sp.toNat - 16 ≤ x.toNat) (u : x.toNat + 8 ≤ sp.toNat) : Cell m x := by
  have := h.low
  have := h.high
  exact ⟨by omega,by omega,(h.stack.area (by omega) (by omega) l (by omega : x.toNat + 8 ≤ sp.toNat + 96)).1.live⟩

private theorem Workspace.push (h : Workspace m sp) (e : s.ram = m)
    (l : sp.toNat - 16 ≤ (s.g 4 - 8).toNat)
    (u : (s.g 4 - 8).toNat + 8 ≤ sp.toNat) : StackSlot s (locked (ScanWrites sp)) := by
  subst m
  have c := h.cell l u
  have hd := h.high
  refine ⟨c,?_⟩
  intro j hj
  have a := Pipes.small_add (a := s.g 4 - 8) (i := j) (by omega)
  refine ⟨.inl ⟨by omega,by omega⟩,fun bad => ?_⟩
  have low : 0x1a00000 ≤ (s.g 4 - 8 + BitVec.ofNat 64 j).toNat := bad.1
  omega

private theorem apart {k : Nat} (b : BitVec n)
    (h : x.toNat + n/8 ≤ 0x1600000) (g : y.toNat + k/8 ≤ 0x1600000)
    (disj : x.toNat + n/8 ≤ y.toNat ∨ y.toNat + k/8 ≤ x.toNat) :
    memLoad (memStore m x b) y k = memLoad m y k :=
  memLoad_after_store_disjoint k (fun _ _ => rfl) g h disj.symm

private theorem localCall (w : Workspace m sp) (bp : Word) (a : Word) (bits : Nat)
    (hi : a.toNat + bits/8 ≤ 0x1600000)
    (off : a.toNat + bits/8 ≤ sp.toNat - 16 ∨ sp.toNat ≤ a.toNat) :
    memLoad (callMem m sp bp) a bits = memLoad m a bits := by
  have lo := w.low
  have up := w.high
  have e := sub8_toNat (a := sp) (by omega)
  have f := sub8_toNat (a := sp-8) (by omega)
  unfold callMem
  rw [apart _ (by omega) hi (by omega),apart _ (by omega) hi (by omega)]

private theorem localByte (w : Workspace m sp) (bp : Word) (a : NameArea x) (le : i ≤ 60) :
    atByte (callMem m sp bp) x i = atByte m x i := by
  have := a.2
  have := w.low
  have e : (x + num i).toNat = x.toNat + i := Pipes.small_add (by omega)
  exact localCall w bp _ _ (by omega) (.inl (by omega))

private theorem compareName (pc : s.pc = 0x204126) (w : Workspace s.ram sp)
    (rsp : s.g 4 = sp) (hx : NameArea (s.g 14)) (hy : NameArea (s.g 3))
    (term : Terminated s.ram (s.g 3) n) :
    ∃ t, Steps (ScanWrites sp) s t ∧ t.pc = 0x204134 ∧ t.ram = callMem s.ram sp (s.g 5) ∧
      t.g 4 = sp ∧ t.g 5 = s.g 5 ∧ t.g 3 = s.g 9 ∧ t.g 14 = s.g 14 ∧
      t.g 15 = s.g 15 ∧ t.g 12 = s.g 12 ∧ t.g 13 = s.g 13 ∧
      ((t.g 0 = 1 ∧ Same s.ram (s.g 14) (s.g 3) 0 n) ∨
      (t.g 0 = 0 ∧ ¬ Same s.ram (s.g 14) (s.g 3) 0 n)) := by
  subst sp
  have lo := w.low
  have hi := w.high
  have e := sub8_toNat (a := s.g 4) (by omega)
  have f := sub8_toNat (a := s.g 4-8) (by omega)
  have a := Steps.refl (ScanWrites (s.g 4)) s
  have a1 := a.next i204126 pc trivial
  have a2 := a1.next i204129 rfl trivial
  have a3 := a2.next i20412c rfl trivial
  have a4 := a3.next i20412f rfl (w.push rfl
    (by change _ ≤ (s.g 4 - 8).toNat; omega) (by change (s.g 4 - 8).toNat + 8 ≤ _; omega))
  have a5 := a4.next i207020 rfl (w.store.push rfl
    (by change _ ≤ (s.g 4-8-8).toNat; omega) (by change (s.g 4-8-8).toNat + 8 ≤ _; omega))
  have a6 := a5.next i207021 rfl trivial
  have a7 := a6.next i207024 rfl trivial
  have a8 := a7.next i207026 rfl trivial
  have a9 := a8.next i207028 rfl trivial
  let mem := callMem s.ram (s.g 4) (s.g 5)
  have ws : Workspace mem (s.g 4) := w.store.store
  have fit := term.fit
  have term' : Terminated mem (s.g 3) n := by
    refine ⟨fit,fun j l => ?_,?_⟩
    · unfold mem
      rw [localByte w _ hy (by omega)]
      exact term.nz j l
    · unfold mem
      rw [localByte w _ hy fit]
      exact term.nul
  have same : Same mem (s.g 14) (s.g 3) 0 n ↔ Same s.ram (s.g 14) (s.g 3) 0 n := by
    unfold Same mem
    constructor
    · intro q j l h
      have z := q j l h
      rw [localByte w _ hx (by omega),localByte w _ hy (by omega)] at z
      exact z
    · intro q j l h
      rw [localByte w _ hx (by omega),localByte w _ hy (by omega)]
      exact q j l h
  let v := i207028.step (i207026.step (i207024.step (i207021.step (i207020.step
    (i20412f.step (i20412c.step (i204129.step (i204126.step s))))))))
  have z0 (q : Word) : ((q.setWidth 32) ^^^ (q.setWidth 32)).setWidth 64 = 0 := by simp
  obtain ⟨t,z,mt,g,zero,ans⟩ := kstep (s := v) (i := 0) rfl ws.data hx hy term'
    (z0 (s.g 1)) (z0 (s.g 0)) (by omega) (ScanWrites (s.g 4))
  have first := a9.trans z
  have ptr : t.g 4 = s.g 4 - 8 - 8 := g 4 (by decide) (by decide) (by decide)
  have mt' : t.ram = mem := mt
  have bp : memLoad t.ram (t.g 4) 64 = s.g 5 := by
    rw [mt',ptr]
    exact memLoad_memStore _ _ (by decide) (by decide) _
  have top : t.g 4 + 8 = s.g 4 - 8 := by rw [ptr,BitVec.sub_add_cancel]
  have ret : memLoad t.ram (t.g 4 + 8) 64 = 0x204134 := by
    rw [mt',top]
    unfold mem callMem
    rw [apart _ (by omega) (by omega) (by omega)]
    exact memLoad_memStore _ _ (by decide) (by decide) _
  have c : Cell t.ram (t.g 4) := by rw [mt',ptr]; exact ws.cell (by omega) (by omega)
  have d : Cell t.ram (t.g 4+8) := by rw [mt',top]; exact ws.cell (by omega) (by omega)
  have low : (memLoad t.ram (t.g 4 + 8) 64).toNat < 2^32 := by rw [ret]; decide
  have done : t.g 4 + 8 + 8 = s.g 4 := by rw [top,BitVec.sub_add_cancel]
  rcases ans with ⟨h,test⟩ | ⟨h,test⟩
  · have f1 := first.next i207048 h trivial
    have f2 := f1.next i20704d rfl c
    have f3 := f2.next i20704e rfl ⟨d,low⟩
    refine ⟨_,f3,ret,mt',done,bp,g 3 (by decide) (by decide) (by decide),
      g 14 (by decide) (by decide) (by decide),g 15 (by decide) (by decide) (by decide),
      g 12 (by decide) (by decide) (by decide),g 13 (by decide) (by decide) (by decide),
      .inl ⟨rfl,same.mp test⟩⟩
  · have f1 := first.next i207046 h c
    have f2 := f1.next i207047 rfl ⟨d,low⟩
    refine ⟨_,f2,ret,mt',done,bp,g 3 (by decide) (by decide) (by decide),
      g 14 (by decide) (by decide) (by decide),g 15 (by decide) (by decide) (by decide),
      g 12 (by decide) (by decide) (by decide),g 13 (by decide) (by decide) (by decide),
      .inr ⟨zero,fun e => test (same.mpr e)⟩⟩

private theorem baseNat (h : i < 256) : (base i).toNat = 0x222ae0 + i * 0x2068 := by
  unfold base num
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

private theorem nameOk (h : i < 256) : NameArea (name i) := by
  have a := baseNat h
  have b : (name i).toNat = (base i).toNat + 40 := Pipes.small_add (a := base i) (i := 40) (by omega)
  exact ⟨by omega,by omega⟩

private theorem nameNext (i : Nat) : name i + 0x2068 = name (i+1) := by
  unfold name base
  change num _ + num 40 + num 0x2068 = num _ + num 40
  rw [num_add,num_add,num_add,show 0x222ae0 + i * 0x2068 + 40 + 0x2068 =
    0x222ae0 + (i+1)*0x2068 + 40 by omega]

private theorem minusField (i : Nat) :
    name i + 0xffffffffffffffd8 = base i ∧ name i + 0xfffffffffffffff4 = base i + 28 ∧
    name i + 0xfffffffffffffff0 = base i + 24 := by
  unfold name
  rw [BitVec.add_assoc,BitVec.add_assoc (base i) 40 0xfffffffffffffff4,
    BitVec.add_assoc (base i) 40 0xfffffffffffffff0]
  exact ⟨BitVec.add_zero _,rfl,rfl⟩

private theorem displaced (b : Word) (n : Nat) (h : b.toNat + n ≤ 0x1600000) :
    (b + num n).toNat = b.toNat + n := by
  unfold num
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (a := n) (by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem Workspace.rd (w : Workspace m sp) (e : s.ram = m)
    {j : Nat} (hi : j + n ≤ 96) : Readable s (sp + num j) n := by
  have := w.low
  have := w.high
  have eq := displaced sp j (by omega)
  exact areaRead (w.stack.area (by omega) (by omega) (by omega) (by omega)) e

private theorem idRead (h : Data m) (e : s.ram = m) (l : i < 256) :
    Readable s (name i + 0xffffffffffffffd8) 8 := by
  rw [(minusField i).1]
  have := baseNat l
  exact h.rd e (by omega) (by omega)

private theorem linkRead (h : Data m) (e : s.ram = m) (l : i < 256) :
    Readable s (name i + 0xfffffffffffffff4) 4 := by
  rw [(minusField i).2.1]
  have := baseNat l
  have d : (base i + 28).toNat = (base i).toNat + 28 := displaced _ 28 (by omega)
  exact h.rd e (by omega) (by omega)

private theorem parentRead (h : Data m) (e : s.ram = m) (l : i < 256) :
    Readable s (name i + 0xfffffffffffffff0) 4 := by
  rw [(minusField i).2.2]
  have := baseNat l
  have d : (base i + 24).toNat = (base i).toNat + 24 := displaced _ 24 (by omega)
  exact h.rd e (by omega) (by omega)

private theorem nextByEq {w : Nat} {a b : BitVec w} {x y : Word} (eq : a = b) :
    (if condHolds 4 (cmpSpec a b) then x else y) = x := by
  rw [condHolds_4,cmpSpec_ZF,eq]
  simp

private theorem nextByNe {w : Nat} {a b : BitVec w} {x y : Word} (ne : a ≠ b) :
    (if condHolds 4 (cmpSpec a b) then x else y) = y := by
  rw [condHolds_4,cmpSpec_ZF,ite_eq_right (mt beq_iff_eq.mp ne)]

private theorem tagged (g : Word) :
    (((mergeGPR 8 1 g).setWidth 8 &&& (mergeGPR 8 1 g).setWidth 8) == 0) = false := by
  rw [lowByte]
  rfl

private theorem screen (pc : s.pc = 0x204110) (d : Data s.ram)
    (node : s.g 14 = name i) (l : i < 256) (P : Word → Prop) :
    ∃ t, Steps P s t ∧ t.ram = s.ram ∧ (∀ j, j ≠ 1 → j ≠ 2 → t.g j = s.g j) ∧
      (t.g 2).setWidth 8 = 1 ∧
      ((t.pc = 0x204126 ∧ Child s.ram ((s.g 8).setWidth 32) i) ∨
       (t.pc = 0x204186 ∧ ¬ Child s.ram ((s.g 8).setWidth 32) i)) := by
  have eq1 : s.g 14 + 0xffffffffffffffd8 = base i := by rw [node,(minusField i).1]
  have eq2 : s.g 14 + 0xfffffffffffffff4 = base i + 28 := by rw [node,(minusField i).2.1]
  have eq3 : s.g 14 + 0xfffffffffffffff0 = base i + 24 := by rw [node,(minusField i).2.2]
  have a := Steps.refl P s
  have b := a.next i204110 pc trivial
  have c := b.next i204112 rfl (by
    change Readable _ (s.g 14 + 0xffffffffffffffd8) 8
    rw [node]
    exact idRead d rfl l)
  have e := c.next i204117 rfl rfl
  have y : (if !(((mergeGPR 8 1 (s.g 1)).setWidth 8 &&&
      (mergeGPR 8 1 (s.g 1)).setWidth 8) == 0) then 0x204186#64 else 0x204176) = 0x204186 := by
    rw [tagged]; rfl
  have keep (j : Gpr) (a : j ≠ 1) (b : j ≠ 2) :
      put (put s.g 2 (mergeGPR 8 1 (s.g 2))) 1 (mergeGPR 8 1 (s.g 1)) j = s.g j := by
    rw [put,ite_eq_right a,put,ite_eq_right b]
  by_cases zero : ino s.ram i = 0
  · have f := e.next i204170 (nextByEq (by
      change memLoad s.ram (s.g 14 + 0xffffffffffffffd8) 64 = 0
      rw [eq1]; exact zero)) trivial
    have g := f.next i204172 rfl trivial
    have j := g.next i204174 rfl rfl
    exact ⟨_,j,rfl,keep,lowByte _ _,.inr ⟨y,fun q => q.1 zero⟩⟩
  have f := e.next i204119 (nextByNe (by
    change memLoad s.ram (s.g 14 + 0xffffffffffffffd8) 64 ≠ 0
    rw [eq1]; exact zero)) (by
    change Readable _ (s.g 14 + 0xfffffffffffffff4) 4
    rw [node]
    exact linkRead d rfl l)
  have g := f.next i20411e rfl rfl
  by_cases gone : links s.ram i = 0
  · have j := g.next i204180 (nextByEq (by
      change memLoad s.ram (s.g 14 + 0xfffffffffffffff4) 32 = 0
      rw [eq2]; exact gone)) trivial
    have k := j.next i204182 rfl trivial
    have z := k.next i204184 rfl rfl
    have yy : (if (((mergeGPR 8 1 (s.g 1)).setWidth 8 &&&
        (mergeGPR 8 1 (s.g 1)).setWidth 8) == 0) then 0x2041c9#64 else 0x204186) = 0x204186 := by
      rw [tagged]; rfl
    exact ⟨_,z,rfl,keep,lowByte _ _,.inr ⟨yy,fun q => q.2.1 gone⟩⟩
  have j := g.next i204120 (nextByNe (by
    change memLoad s.ram (s.g 14 + 0xfffffffffffffff4) 32 ≠ 0
    rw [eq2]; exact gone)) (by
    change Readable _ (s.g 14 + 0xfffffffffffffff0) 4
    rw [node]
    exact parentRead d rfl l)
  have k := j.next i204124 rfl rfl
  have branch : (if !(condHolds 4 (cmpSpec (memLoad s.ram (s.g 14 + 0xfffffffffffffff0) 32)
      ((s.g 8).setWidth 32))) then 0x204170#64 else 0x204126) =
      if parent s.ram i = (s.g 8).setWidth 32 then 0x204126 else 0x204170 := by
    rw [eq3,condHolds_4,cmpSpec_ZF]; simp [parent] <;> rfl
  by_cases inDir : parent s.ram i = (s.g 8).setWidth 32
  · exact ⟨_,k,rfl,fun j _ b => show put s.g 2 _ j = _ from ite_eq_right b,
      lowByte _ _,.inl ⟨branch.trans (ite_eq_left inDir),zero,gone,inDir⟩⟩
  have m1 := k.next i204170 (branch.trans (ite_eq_right inDir)) trivial
  have m2 := m1.next i204172 rfl trivial
  have m3 := m2.next i204174 rfl rfl
  exact ⟨_,m3,rfl,keep,lowByte _ _,.inr ⟨y,fun q => inDir q.2.2⟩⟩

variable {c : Scan}

private theorem Locals.after (a : Locals c m) (bp : Word) :
    Locals c (callMem m c.stack bp) := by
  have w := a.room
  have lo := w.low
  have hi := w.high
  have fit := a.term.fit
  have restore (j bits : Nat) (bound : j + bits / 8 ≤ 96) :
      memLoad (callMem m c.stack bp) (c.stack + num j) bits = memLoad m (c.stack + num j) bits := by
    have := displaced c.stack j (by omega)
    exact localCall w bp _ _ (by omega) (.inr (by omega))
  refine ⟨w.store.store,a.leafArea,⟨fit,?_,?_⟩,?_,(restore _ _ (by decide)).trans a.rbx,
    (restore _ _ (by decide)).trans a.r14,(restore _ _ (by decide)).trans a.r15,
    (restore _ _ (by decide)).trans a.r8,(restore _ _ (by decide)).trans a.r11⟩
  · intro j l
    rw [localByte w _ a.leafArea (by omega)]
    exact a.term.nz _ l
  · rw [localByte w _ a.leafArea fit]
    exact a.term.nul
  · intro j hj
    have := baseNat hj
    have hl : (base j + 28).toNat = (base j).toNat + 28 := displaced _ 28 (by omega)
    have hp : (base j + 24).toNat = (base j).toNat + 24 := displaced _ 24 (by omega)
    rw [← a.check j hj]
    unfold Matches Child ino links parent
    rw [localCall w bp (base j) 64 (by omega) (.inl (by omega)),
      localCall w bp (base j + 28) 32 (by omega) (.inl (by omega)),
      localCall w bp (base j + 24) 32 (by omega) (.inl (by omega))]
    apply and_congr_right
    intro _
    unfold Same
    constructor
    · intro f x l h
      have eq := f x l h
      rw [localByte w _ (nameOk hj) (by omega),localByte w _ a.leafArea (by omega)] at eq
      exact eq
    · intro f x l h
      rw [localByte w _ (nameOk hj) (by omega),localByte w _ a.leafArea (by omega)]
      exact f x l h

private structure WalkScan (c : Scan) (s : View) (i : Nat) : Prop where
  exitBit : s.g 10 = 1
  mem : Locals c s.ram
  sp : s.g 4 = c.stack
  bp : s.g 5 = c.stack + 96
  leaf : s.g 3 = c.leaf
  dir : (s.g 8).setWidth 32 = c.dir
  last : (s.g 11).setWidth 8 = c.last
  buf : s.g 12 = c.buf
  pos : s.g 13 = c.pos
  ptr : s.g 14 = name i
  counter : s.g 15 = num i - 256

private theorem WalkScan.keep (a : WalkScan c s i) (h : t.ram = s.ram)
    (g : ∀ j, j ≠ 1 → j ≠ 2 → t.g j = s.g j) : WalkScan c t i := by
  refine ⟨(g 10 (by decide) (by decide)).trans a.exitBit,h.symm ▸ a.mem,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (g 4 (by decide) (by decide)).trans a.sp
  · exact (g 5 (by decide) (by decide)).trans a.bp
  · exact (g 3 (by decide) (by decide)).trans a.leaf
  · rw [g 8 (by decide) (by decide),a.dir]
  · rw [g 11 (by decide) (by decide),a.last]
  · exact (g 12 (by decide) (by decide)).trans a.buf
  · exact (g 13 (by decide) (by decide)).trans a.pos
  · exact (g 14 (by decide) (by decide)).trans a.ptr
  · exact (g 15 (by decide) (by decide)).trans a.counter

private theorem stackAt (bp : x = sp + 96) (j : Nat) {d : Word} (off : (96 : Word) + d = num j) :
    x + d = sp + num j := by rw [bp,BitVec.add_assoc,off]

private theorem compareRestore (pc : s.pc = 0x204126) (a : WalkScan c s i) (l : i < 256) :
    ∃ t, Steps (ScanWrites c.stack) s t ∧ WalkScan c t i ∧ (t.g 2).setWidth 8 = 1 ∧
      ((t.pc = 0x204152 ∧ Same s.ram (name i) c.leaf 0 c.len) ∨
       (t.pc = 0x204186 ∧ ¬ Same s.ram (name i) c.leaf 0 c.len)) := by
  obtain ⟨v,z,reach,mem,sp,bp,_,ptr,ctr,buf,pos,res⟩ :=
    compareName pc a.mem.room a.sp (a.ptr.symm ▸ nameOk l) (a.leaf.symm ▸ a.mem.leafArea)
      (n := c.len) (by rw [a.leaf]; exact a.mem.term)
  have saved : Locals c v.ram := mem.symm ▸ a.mem.after (s.g 5)
  have frame := bp.trans a.bp
  have r := saved.room
  have b1 := z.next i204134 reach trivial
  have b2 := b1.next i204136 rfl (by
    change Readable _ (v.g 5 + 0xffffffffffffffd7) 1
    rw [stackAt (d := 0xffffffffffffffd7) frame 55 rfl]
    refine r.rd (n := 1) (j := 55) ?_ (by decide)
    rfl)
  have b3 := b2.next i20413b rfl trivial
  have b4 := b3.next i204141 rfl trivial
  have b5 := b4.next i204144 rfl (by
    change Readable _ (v.g 5 + 0xffffffffffffffd0) 4
    rw [stackAt (d := 0xffffffffffffffd0) frame 48 rfl]
    refine r.rd (n := 4) (j := 48) ?_ (by decide)
    rfl)
  have b6 := b5.next i204148 rfl (by
    change Readable _ (v.g 5 + 0xffffffffffffffa8) 8
    rw [stackAt (d := 0xffffffffffffffa8) frame 8 rfl]
    refine r.rd (n := 8) (j := 8) ?_ (by decide)
    rfl)
  have b7 := b6.next i20414c rfl trivial
  have b8 := b7.next i20414e rfl trivial
  have b9 := b8.next i204150 rfl rfl
  let t := i204150.step (i20414e.step (i20414c.step (i204148.step (i204144.step
    (i204141.step (i20413b.step (i204136.step (i204134.step v))))))))
  have post : WalkScan c t i := by
    refine ⟨rfl,saved,sp,frame,?_,?_,?_,buf.trans a.buf,pos.trans a.pos,
      ptr.trans a.ptr,ctr.trans a.counter⟩
    · change memLoad v.ram (v.g 5 + 0xffffffffffffffa8) 64 = _
      rw [stackAt (d := 0xffffffffffffffa8) frame 8 rfl,saved.rbx]
    · change ((memLoad v.ram (v.g 5 + 0xffffffffffffffd0) 32).setWidth 64).setWidth 32 = _
      rw [lo_of_setWidth64,stackAt (d := 0xffffffffffffffd0) frame 48 rfl,saved.r8]
    · change (((memLoad v.ram (v.g 5 + 0xffffffffffffffd7) 8).setWidth 32).setWidth 64).setWidth 8 = _
      rw [trimByte,stackAt (d := 0xffffffffffffffd7) frame 55 rfl,saved.r11]
  have br : t.pc = (if (((v.g 0).setWidth 32 &&& (v.g 0).setWidth 32) == 0)
      then 0x204182 else 0x204152) := rfl
  rw [a.ptr,a.leaf] at res
  rcases res with ⟨h,yes⟩ | ⟨h,no⟩
  · rw [h] at br
    exact ⟨t,b9,post,lowByte _ _,.inl ⟨br,yes⟩⟩
  · rw [h] at br
    have d := b9.next i204182 br trivial
    have f := d.next i204184 rfl rfl
    have pc' : (if (((mergeGPR 8 1 (v.g 1)).setWidth 8 &&&
        (mergeGPR 8 1 (v.g 1)).setWidth 8) == 0) then 0x2041c9#64 else 0x204186) = 0x204186 := by
      rw [tagged]; rfl
    exact ⟨_,f,post.keep rfl (fun _ _ _ => rfl),lowByte _ _,.inr ⟨pc',no⟩⟩

private theorem iteration (pc : s.pc = 0x204110) (a : WalkScan c s i) (l : i < 256) :
    ∃ t, Steps (ScanWrites c.stack) s t ∧ WalkScan c t i ∧ (t.g 2).setWidth 8 = 1 ∧
      ((t.pc = 0x204152 ∧ c.matchAt i) ∨ (t.pc = 0x204186 ∧ ¬ c.matchAt i)) := by
  obtain ⟨v,z,mem,g,tag,ans⟩ := screen pc a.mem.room.data a.ptr l (ScanWrites c.stack)
  have b := a.keep mem g
  rw [a.dir] at ans
  rcases ans with ⟨p,h⟩ | ⟨p,h⟩
  · obtain ⟨t,y,d,tag',ans'⟩ := compareRestore p b l
    rw [mem] at ans'
    refine ⟨t,z.trans y,d,tag',?_⟩
    rcases ans' with ⟨q,test⟩ | ⟨q,test⟩
    · exact .inl ⟨q,(a.mem.check i l).mp ⟨h,test⟩⟩
    · exact .inr ⟨q,fun bad => test ((a.mem.check i l).mpr bad).2⟩
  · exact ⟨v,z,b,tag,.inr ⟨p,fun bad => h ((a.mem.check i l).mpr bad).1⟩⟩

private theorem lastPC (a : WalkScan c s i) :
    (if (((s.g 11).setWidth 8 &&& (s.g 11).setWidth 8) == 0)
      then 0x2041a8#64 else 0x2041da) = c.resume := by
  rw [a.last]; simp [Scan.resume] <;> rfl

private theorem endMiss (pc : s.pc = 0x204196) (a : WalkScan c s i)
    (tag : (s.g 2).setWidth 8 = 1) :
    ∃ t, Steps (ScanWrites c.stack) s t ∧ t.g 10 = 1 ∧ Found c t 0xffffffff := by
  have w := a.mem.room
  have z := Steps.refl (ScanWrites c.stack) s
  have b := z.next i204196 pc trivial
  have d := b.next i20419b rfl (by
    change Readable _ (s.g 5 + 0xffffffffffffffc0) 8
    rw [stackAt (d := 0xffffffffffffffc0) a.bp 32 rfl]
    refine w.rd (n := 8) (j := 32) ?_ (by decide)
    rfl)
  have e := d.next i20419f rfl (by
    change Readable _ (s.g 5 + 0xffffffffffffffc8) 8
    rw [stackAt (d := 0xffffffffffffffc8) a.bp 40 rfl]
    refine w.rd (n := 8) (j := 40) ?_ (by decide)
    rfl)
  have f := e.next i2041a3 rfl trivial
  have g := f.next i2041a6 rfl rfl
  have last : (if !(((s.g 11).setWidth 8 &&& (s.g 11).setWidth 8) == 0)
      then 0x2041da#64 else 0x2041a8) = c.resume := by
    rw [← lastPC a]
    cases (((s.g 11).setWidth 8 &&& (s.g 11).setWidth 8) == 0) <;> rfl
  refine ⟨_,g,a.exitBit,last,rfl,a.sp,a.bp,a.leaf,a.dir,a.last,a.buf,a.pos,?_,?_,tag⟩
  · change memLoad s.ram (s.g 5 + 0xffffffffffffffc0) 64 = _
    rw [stackAt (d := 0xffffffffffffffc0) a.bp 32 rfl,a.mem.r14]
  · change memLoad s.ram (s.g 5 + 0xffffffffffffffc8) 64 = _
    rw [stackAt (d := 0xffffffffffffffc8) a.bp 40 rfl,a.mem.r15]

private theorem endHit (pc : s.pc = 0x204152) (a : WalkScan c s i)
    (tag : (s.g 2).setWidth 8 = 1) :
    ∃ t, Steps (ScanWrites c.stack) s t ∧ t.g 10 = 1 ∧ Found c t (num i) := by
  have w := a.mem.room
  have hi := w.high
  have low := w.low
  have loc := stackAt (d := 0xffffffffffffffb8) a.bp 24 rfl
  have loc1 := stackAt (d := 0xffffffffffffffc0) a.bp 32 rfl
  have loc2 := stackAt (d := 0xffffffffffffffc8) a.bp 40 rfl
  have e0 := displaced c.stack 24 (by omega)
  have e1 := displaced c.stack 32 (by omega)
  have e2 := displaced c.stack 40 (by omega)
  have addr : s.g 15 + 256 = num i := by rw [a.counter,BitVec.sub_add_cancel]
  let m := memStore s.ram (s.g 5 + 0xffffffffffffffb8) (s.g 15 + 256)
  have w' : Workspace m c.stack := w.store
  have z := Steps.refl (ScanWrites c.stack) s
  have b := z.next i204152 pc trivial
  have d := b.next i204159 rfl (by
    change WritableBytes _ (s.g 5 + 0xffffffffffffffb8) 8 _
    rw [loc]
    refine areaWrite (w.stack.area (by omega) (by omega) (by omega) (by omega)) ?_ ?_
    · rfl
    intro j hj
    have := Pipes.small_add (a := c.stack + num 24) (i := j) (by omega)
    exact .inr ⟨by omega,by omega⟩)
  have e := d.next i20415d rfl trivial
  have f := e.next i20415f rfl trivial
  have g := f.next i204161 rfl rfl
  have go : (if !(((((s.g 1).setWidth 32 ^^^ (s.g 1).setWidth 32).setWidth 64).setWidth 8 &&&
      (((s.g 1).setWidth 32 ^^^ (s.g 1).setWidth 32).setWidth 64).setWidth 8) == 0)
      then 0x204186#64 else 0x204163) = 0x204163 := by simp
  have h := g.next i204163 go trivial
  have j := h.next i2041c9 rfl (by
    change Readable _ (s.g 5 + 0xffffffffffffffc0) 8
    rw [loc1]
    refine w'.rd (n := 8) (j := 32) ?_ (by decide)
    rfl)
  have k := j.next i2041cd rfl (by
    change Readable _ (s.g 5 + 0xffffffffffffffc8) 8
    rw [loc2]
    refine w'.rd (n := 8) (j := 40) ?_ (by decide)
    rfl)
  have u := k.next i2041d1 rfl (by
    change Readable _ (s.g 5 + 0xffffffffffffffb8) 8
    rw [loc]
    refine w'.rd (n := 8) (j := 24) rfl (by decide))
  have v := u.next i2041d5 rfl trivial
  have t := v.next i2041d8 rfl rfl
  refine ⟨_,t,a.exitBit,lastPC (s := s) a,?_,a.sp,a.bp,a.leaf,a.dir,a.last,a.buf,a.pos,?_,?_,tag⟩
  · change memLoad m (s.g 5 + 0xffffffffffffffb8) 64 = _
    exact (memLoad_memStore _ _ (by decide) (by decide) (s.g 15 + 256)).trans addr
  · change memLoad m (s.g 5 + 0xffffffffffffffc0) 64 = _
    unfold m
    rw [loc,loc1,apart _ (by omega) (by omega) (by omega),a.mem.r14]
  · change memLoad m (s.g 5 + 0xffffffffffffffc8) 64 = _
    unfold m
    rw [loc,loc2,apart _ (by omega) (by omega) (by omega),a.mem.r15]

private theorem advance (pc : s.pc = 0x204186) (a : WalkScan c s i) (l : i < 256) :
    ∃ t, Steps (ScanWrites c.stack) s t ∧ WalkScan c t (i+1) ∧ t.g 2 = s.g 2 ∧
      ((t.pc = 0x204196 ∧ i+1 = 256) ∨ (t.pc = 0x204110 ∧ i+1 < 256)) := by
  have z := Steps.refl (ScanWrites c.stack) s
  have b := z.next i204186 pc trivial
  have d := b.next i20418d rfl trivial
  have e := d.next i204190 rfl rfl
  have plus : s.g 15 + 1 = num (i+1) - 256 := by
    rw [a.counter,← num_inc,BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,
      BitVec.add_assoc,BitVec.add_comm (-(256 : Word)),BitVec.add_assoc]
  refine ⟨_,e,⟨a.exitBit,a.mem,a.sp,a.bp,a.leaf,a.dir,a.last,a.buf,a.pos,?_,plus⟩,rfl,?_⟩
  · change s.g 14 + 0x2068#64 = _
    rw [a.ptr]; exact nameNext i
  · change ((if !(s.g 15 + 1 == 0) then 0x204110#64 else 0x204196) = 0x204196 ∧ _) ∨
      ((if !(s.g 15 + 1 == 0) then 0x204110#64 else 0x204196) = 0x204110 ∧ _)
    rw [plus]
    by_cases endAt : i+1 = 256
    · rw [endAt]; exact .inl ⟨rfl,rfl⟩
    · have ne : num (i+1) - 256 ≠ 0 := by
        intro eq
        have eq' : num (i+1) = 256 := by
          rw [← BitVec.sub_add_cancel (num (i+1)) 256,eq]; rfl
        have val := congrArg BitVec.toNat eq'
        rw [num_small (by omega)] at val
        exact endAt val
      exact .inr ⟨by simp; exact ne,by omega⟩

private theorem skip {test : Nat → Prop} {v : Word} (no : ¬test i)
    (nxt : First test (i+1) v) : First test i v := by
  rcases nxt with ⟨h,z⟩ | ⟨j,lo,hi,h,y,z⟩
  · refine .inl ⟨h,fun j l b => ?_⟩
    by_cases e : i = j
    · exact e ▸ no
    exact z j (by omega) b
  · refine .inr ⟨j,by omega,hi,h,y,fun x a b => ?_⟩
    by_cases e : i = x
    · exact e ▸ no
    exact z x (by omega) b

private theorem scanLoop {s : View} {i : Nat} (pc : s.pc = 0x204110)
    (a : WalkScan c s i) (l : i < 256) :
    ∃ t v, Steps (ScanWrites c.stack) s t ∧ t.g 10 = 1 ∧ Found c t v ∧ First c.matchAt i v := by
  obtain ⟨t,z,b,tag,ans⟩ := iteration pc a l
  rcases ans with ⟨p,yes⟩|⟨p,no⟩
  · obtain ⟨u,g,flag,h⟩ := endHit p b tag
    exact ⟨_,_,z.trans g,flag,h,.inr ⟨i,Nat.le_refl _,l,rfl,yes,by intros; omega⟩⟩
  obtain ⟨u,y,d,eq,next⟩ := advance p b l
  rcases next with ⟨q,done⟩|⟨q,lt⟩
  · obtain ⟨v,f,flag,h⟩ := endMiss q d (by rw [eq,tag])
    exact ⟨_,_,(z.trans y).trans f,flag,h,skip no (.inl ⟨rfl,by intros; omega⟩)⟩
  obtain ⟨v,idx,f,flag,h,first⟩ := scanLoop q d lt
  exact ⟨v,idx,(z.trans y).trans f,flag,h,skip no first⟩
termination_by 256 - i

private def spills (m : Ram) (sp ax : Word) (dir : Dword) (last : Byte) :=
  memStore (memStore (memStore m (sp + num 24) ax) (sp + num 48) dir) (sp + num 55) last

private theorem spillKeep {ax : Word} {dir : Dword} {last : Byte} {bits : Nat}
    (w : Workspace m sp) (high : x.toNat + bits/8 ≤ 0x1600000)
    (off : (x.toNat + bits/8 ≤ sp.toNat + 24 ∨ sp.toNat + 32 ≤ x.toNat) ∧
      x.toNat + bits/8 ≤ sp.toNat + 48) :
    memLoad (spills m sp ax dir last) x bits = memLoad m x bits := by
  have := w.high
  have a := displaced sp 24 (by omega)
  have b := displaced sp 48 (by omega)
  have e := displaced sp 55 (by omega)
  unfold spills
  rw [apart last (by omega) high (by omega),apart dir (by omega) high (by omega),
    apart ax (by omega) high (by omega)]

private theorem spillByte {ax : Word} {dir : Dword} {last : Byte}
    (w : Workspace m sp) (a : NameArea x) (le : i ≤ 60) :
    atByte (spills m sp ax dir last) x i = atByte m x i := by
  have := w.low
  have := a.2
  have := displaced x i (by omega)
  unfold atByte
  exact spillKeep w (by omega) (by omega)

private theorem spillLocals (w : Workspace c.mem c.stack) (ha : NameArea c.leaf)
    (tn : Terminated c.mem c.leaf c.len)
    (saved : memLoad c.mem (c.stack + num 8) 64 = c.leaf)
    (inoSaved : memLoad c.mem (c.stack + num 32) 64 = c.inoOut)
    (dirSaved : memLoad c.mem (c.stack + num 40) 64 = c.dirOut) (ax : Word) :
    Locals c (spills c.mem c.stack ax c.dir c.last) := by
  have lo := w.low
  have hi := w.high
  have fit := tn.fit
  have a := displaced c.stack 8 (by omega)
  have b := displaced c.stack 32 (by omega)
  have e := displaced c.stack 40 (by omega)
  have k := displaced c.stack 48 (by omega)
  have j := displaced c.stack 55 (by omega)
  refine ⟨w.store.store.store,ha,⟨fit,?_,?_⟩,?_,?_,?_,?_,?_,memLoad_memStore_8 _ _ _⟩
  · intro j l
    rw [spillByte w ha (by omega)]
    exact tn.nz j l
  · rw [spillByte w ha fit]
    exact tn.nul
  · intro i lt
    have := baseNat lt
    have : (base i + 28).toNat = (base i).toNat + 28 := displaced _ 28 (by omega)
    have : (base i + 24).toNat = (base i).toNat + 24 := displaced _ 24 (by omega)
    unfold Scan.matchAt Matches Child ino links parent
    rw [spillKeep w (by omega) (by omega),spillKeep w (by omega) (by omega),
      spillKeep w (by omega) (by omega)]
    apply and_congr_right
    intro _
    unfold Same
    constructor
    · intro f x l h
      have eq := f x l h
      rw [spillByte w (nameOk lt) (by omega),spillByte w ha (by omega)] at eq
      exact eq
    · intro f x l h
      rw [spillByte w (nameOk lt) (by omega),spillByte w ha (by omega)]
      exact f x l h
  · rw [spillKeep w (by omega) (by omega),saved]
  · rw [spillKeep w (by omega) (by omega),inoSaved]
  · rw [spillKeep w (by omega) (by omega),dirSaved]
  · unfold spills
    rw [apart c.last (by omega) (by omega) (by omega)]
    exact memLoad_memStore _ _ (by decide) (by decide) _

private theorem spillWrite (w : Workspace s.ram sp) {j : Nat}
    (inside : j + n ≤ 96) (ok : j = 24 ∧ n = 8 ∨ j = 48 ∧ n = 4 ∨ j = 55 ∧ n = 1) :
    WritableBytes s (sp + num j) n (locked (LookupWrites sp)) := by
  have := w.low
  have := w.high
  have := displaced sp j (by omega)
  refine areaWrite (w.stack.area (by omega) (by omega) (by omega) (by omega)) rfl ?_
  intro t ht
  have := Pipes.small_add (a := sp + num j) (i := t) (by omega)
  unfold LookupWrites ScanWrites
  omega

private theorem prepareScan (flag : s.g 10 = 1) (pc : s.pc = 0x2040f5) (w : Workspace s.ram (s.g 4))
    (bp : s.g 5 = s.g 4 + 96) (ha : NameArea (s.g 3))
    (tn : Terminated s.ram (s.g 3) n) (saved : memLoad s.ram (s.g 4 + num 8) 64 = s.g 3) :
    ∃ t, Steps (LookupWrites (s.g 4)) s t ∧ t.pc = 0x204110 ∧ WalkScan (capture s n) t 1 := by
  have ax := stackAt (d := 0xffffffffffffffb8) bp 24 rfl
  have dir := stackAt (d := 0xffffffffffffffd0) bp 48 rfl
  have last := stackAt (d := 0xffffffffffffffd7) bp 55 rfl
  have z := Steps.refl (LookupWrites (s.g 4)) s
  have a := z.next i2040f5 pc trivial
  have b := a.next i2040fc rfl trivial
  have e := b.next i204102 rfl (by
    change WritableBytes _ (s.g 5 + 0xffffffffffffffb8) 8 _
    rw [ax]
    refine spillWrite ?_ (by decide) (by decide)
    exact w)
  have f := e.next i204106 rfl (by
    change WritableBytes _ (s.g 5 + 0xffffffffffffffd0) 4 _
    rw [dir]
    refine spillWrite ?_ (by decide) (by decide)
    exact w.store)
  have g := f.next i20410a rfl (by
    change WritableBytes _ (s.g 5 + 0xffffffffffffffd7) 1 _
    rw [last]
    refine spillWrite ?_ (by decide) (by decide)
    exact w.store.store)
  have y := g.next i20410e rfl trivial
  refine ⟨_,y,rfl,flag,?_,rfl,bp,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  change Locals (capture s n) (memStore (memStore (memStore s.ram
    (s.g 5 + 0xffffffffffffffb8) (s.g 0)) (s.g 5 + 0xffffffffffffffd0)
    ((s.g 8).setWidth 32)) (s.g 5 + 0xffffffffffffffd7) ((s.g 11).setWidth 8))
  rw [ax,dir,last]
  exact spillLocals (c := capture s n) w ha tn saved rfl rfl (s.g 0)

variable {xs : Bytes} {src dst : Word} {who : Fin 16}
private theorem keyEnd (xs : Bytes) : keyByte xs xs.length = 0 := by simp [keyByte]

private theorem child_bounded (m : Ram) (d : Dword) (part : Bytes) (j : Nat)
    (h : childSlot m d part = some j) : j < 256 := by
  have p := childSlot_first m d part
  rw [h] at p
  exact p.2.1

private theorem choose_bounded (a : Tree m) (l : i < 256) (x : Bytes) {j : Nat}
    (eq : choose m i x = some j) : j < 256 := by
  unfold choose at eq
  split at eq
  · exact Option.some.inj eq ▸ l
  split at eq
  · exact Option.some.inj eq ▸ a.bound i l
  exact child_bounded _ _ _ _ eq

private theorem strideEq (h : i < 256) : strideAt (num i) = num (i * 0x2068) := by
  have e : (num i).toInt = (i : Int) := by
    rw [BitVec.toInt_eq_toNat_cond,num_small (by omega),ite_eq_left (by omega)]
  unfold strideAt
  rw [e,show (0x2068#64).toInt = 8296 by rfl,show (i : Int) * 8296 = ((i*8296 : Nat) : Int)
    by omega,BitVec.ofInt_natCast]
  rfl

private theorem slotAddr (h : i < 256) (e : x = num i) :
    strideAt x + 0x222ae0 = base i := by
  rw [e,strideEq h,BitVec.add_comm]
  exact num_add _ _

private theorem locPath (h : i < 256) : (pathA + num i).toNat = 0x629300 + i := by
  have hp : pathA.toNat = 0x629300 := rfl
  rw [displaced _ _ (by omega),hp]

private theorem locLeaf (h : i ≤ 60) : (leafA + num i).toNat = 0x629400 + i := by
  have hp : leafA.toNat = 0x629400 := rfl
  rw [displaced _ _ (by omega),hp]

private theorem leafWritable (d : Data s.ram) (h : i ≤ 60) :
    WritableBytes s (leafA + num i) 1 (locked leafWrites) := by
  have := locLeaf h
  have hl : leafA.toNat = 0x629400 := rfl
  refine areaWrite (Live.area d (by decide) (by decide) (by omega) (by omega)) ?_ ?_
  · rfl
  intro j hj
  have := Pipes.small_add (a := leafA + num i) (i := j) (by omega)
  exact ⟨by omega,by omega⟩

variable {start : Nat}

private theorem Piece.store (p : Piece m start xs) (h : i ≤ 60) (b : Byte) :
    Piece (memStore m (leafA + num i) b) start xs := by
  have cap := p.fits
  have := locLeaf h
  have eq (j : Nat) (l : j ≤ xs.length) :
      atByte (memStore m (leafA + num i) b) pathA (start+j) = atByte m pathA (start+j) := by
    have := locPath (i := start+j) (by omega)
    exact apart b (by omega) (by omega) (by omega)
  refine ⟨cap,fun j l => (eq _ (by omega)).trans (p.data _ l),p.nonzero,p.ordinary,?_⟩
  rw [eq _ (Nat.le_refl _)]
  exact p.stop

private theorem widenByte (b d : Byte) :
    ((((b.setWidth 32).setWidth 64).setWidth 32) == d.setWidth 32) = (b == d) := by
  rw [lo_of_setWidth64,Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]
  constructor
  · intro eq
    have := congrArg (BitVec.setWidth 8) eq
    rw [BitVec.setWidth_setWidth (by decide),BitVec.setWidth_setWidth (by decide)] at this
    simpa using this
  · intro eq; rw [eq]

private theorem trimIndex (h : i < 256) : ((num i).setWidth 32).setWidth 64 = num i := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth,num_small (by omega)]
  omega

private theorem partRead (pc : s.pc = 0x203ff0) (d : Data s.ram)
    (a : PartRegs s start i) (lt : start+i < 256) :
    ∃ t, Steps leafWrites s t ∧ t.ram = s.ram ∧ (∀ j, j ≠ 2 → t.g j = s.g j) ∧
      (t.g 2).setWidth 8 = atByte s.ram pathA (start+i) ∧
      ((t.pc = 0x204030 ∧ (atByte s.ram pathA (start+i) = 0 ∨
          atByte s.ram pathA (start+i) = 0x2f)) ∨
       (t.pc = 0x203ffe ∧ atByte s.ram pathA (start+i) ≠ 0 ∧
          atByte s.ram pathA (start+i) ≠ 0x2f)) := by
  let x := s.g 12 + (s.g 13 <<< 0) + 0
  have addr : x = pathA + num (start+i) := by unfold x; rw [a.buf,a.index]; simp
  have eq : memLoad s.ram x 8 = atByte s.ram pathA (start+i) := by rw [addr]; rfl
  have loc := locPath lt
  have z := Steps.refl leafWrites s
  have b := z.next i203ff0 pc (by
    change Readable s x 1
    rw [addr]
    exact d.rd rfl (by omega) (by omega))
  have c := b.next i203ff5 rfl trivial
  have f := c.next i203ff7 rfl rfl
  let ch := memLoad s.ram x 8
  let reg32 := ((ch.setWidth 32).setWidth 64).setWidth 32
  have keep (j : Gpr) (ne : j ≠ 2) :
      put s.g 2 ((ch.setWidth 32).setWidth 64) j = s.g j := ite_eq_right ne
  have zero : ((reg32 &&& reg32) == 0) = (atByte s.ram pathA (start+i) == 0) := by
    rw [BitVec.and_self]
    exact (widenByte ch 0).trans (congrArg (· == (0 : Byte)) eq)
  by_cases nul : atByte s.ram pathA (start+i) = 0
  · have branch : (if ((reg32 &&& reg32) == 0) then 0x204030#64 else 0x203ff9) = 0x204030 := by
      rw [zero,nul]; rfl
    exact ⟨_,f,rfl,keep,(trimByte ch).trans eq,.inl ⟨branch,.inl nul⟩⟩
  have branch : (if ((reg32 &&& reg32) == 0) then 0x204030#64 else 0x203ff9) = 0x203ff9 :=
    ite_eq_right (by rw [zero,beq_iff_eq]; exact nul)
  have g := f.next i203ff9 branch trivial
  have h := g.next i203ffc rfl rfl
  have cmp : condHolds 4 (cmpSpec reg32 0x2f#32) = (atByte s.ram pathA (start+i) == 0x2f) := by
    rw [condHolds_4,cmpSpec_ZF]
    exact (widenByte ch 0x2f).trans (congrArg (· == (0x2f : Byte)) eq)
  refine ⟨_,h,rfl,keep,(trimByte ch).trans eq,?_⟩
  by_cases slash : atByte s.ram pathA (start+i) = 0x2f
  · exact .inl ⟨ite_eq_left (cmp.trans (beq_iff_eq.mpr slash)),.inr slash⟩
  · exact .inr ⟨ite_eq_right (fun h => slash (beq_iff_eq.mp (cmp.symm.trans h))),nul,slash⟩

private theorem partAdvance (pc : s.pc = 0x203ffe) (d : Data s.ram)
    (a : PartRegs s start i) (lt : start+i+1 < 256) (short : i < 60) :
    ∃ t, Steps leafWrites s t ∧ t.pc = 0x203ff0 ∧
      t.ram = memStore s.ram (leafA + num i) ((s.g 2).setWidth 8) ∧
      PartRegs t start (i+1) ∧ SavedPart s t := by
  have z := Steps.refl leafWrites s
  have b := z.next i203ffe pc trivial
  have c := b.next i204002 rfl rfl
  have ne : s.g 1 ≠ 0x3c#64 := by
    intro bad
    have e := congrArg BitVec.toNat (a.count.symm.trans bad)
    rw [num_small (by omega)] at e
    change i = 60 at e
    omega
  have e := c.next i204008 (nextByNe ne) trivial
  have addr : s.g 3 + (s.g 1 <<< 0) + 0 = leafA + num i := by rw [a.leaf,a.count]; simp
  have f := e.next i20400b rfl (by
    change WritableBytes _ (s.g 3 + (s.g 1 <<< 0) + 0) 1 _
    rw [addr]
    refine leafWritable ?_ (by omega)
    exact d)
  have g := f.next i20400e rfl trivial
  have h := g.next i204011 rfl trivial
  have k := h.next i204018 rfl rfl
  have eq : s.g 13 + 1 = num (start+(i+1)) := by rw [a.index,num_inc,Nat.add_assoc]
  have branch : (if !(condHolds 4 (cmpSpec (s.g 13 + 1) 0x100#64))
      then 0x203ff0#64 else 0x20401a) = 0x203ff0 := by
    rw [eq,condHolds_4,cmpSpec_ZF]
    simp
    intro bad
    have e := congrArg BitVec.toNat bad
    rw [num_small (by omega)] at e
    change start+(i+1) = 256 at e
    omega
  refine ⟨_,k,branch,?_,⟨a.buf,a.leaf,eq,?_⟩,rfl,rfl,rfl,rfl,rfl⟩
  · change memStore s.ram (s.g 3 + (s.g 1 <<< 0) + 0) _ = _
    rw [addr]; rfl
  · change s.g 1 + 1 = _
    rw [a.count,num_inc]

private theorem slotWord32 (h : i < 256) :
    (BitVec.ofNat 32 i).setWidth 64 = num i := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat,num_small (by omega)]
  omega

private theorem fieldEq (h : i < 256) (d : Word) :
    inodeOffset (BitVec.ofNat 32 i) + (0x222ae0 + d) = base i + d := by
  rw [← BitVec.add_assoc]
  exact congrArg (· + d) (slotAddr h (slotWord32 h))

private theorem procField (d : Data m) (who : Fin 16) {n : Nat} (l : n ≤ 0x38c) :
    LowArea m (Roles.procAddr who + num n) 4 := by
  have pos : (Roles.procAddr who).toNat = 0x20d210 + who.val * 912 := by
    unfold Roles.procAddr
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have := displaced (Roles.procAddr who) n (by omega)
  exact Live.area d (by decide) (by decide) (by omega) (by omega)

private theorem active32 (h : i < 256) : BitVec.ofNat 32 i ≠ 0xffffffff#32 := by
  intro e
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at this
  change i = 4294967295 at this
  omega

private theorem nonemptyBranch (o : Ordinary r) (h : Reached r k root 0x203f41)
    (map : Direct.Mapped r k root) (buf : reg (stage r k) 12 = pathA)
    (bf : CharBuffer (r.state k).cpu.external pathA 256)
    (val : reg (stage r k) 0 = num xs.length) (fit : xs.length < 256)
    (copied : HoldsName (r.state k).cpu.external pathA xs) (nz : keyByte xs 0 ≠ 0) :
    Reached r (k+5) root 0x203f57 ∧ reg (stage r (k+5)) 0 = ((keyByte xs 0).setWidth 32).setWidth 64 ∧
    (∀ j, j ≠ 0 → reg (stage r (k+5)) j = reg (stage r k) j) ∧
    Flow r k (k+5) (fun _ => False) ∧ Direct.Mapped r (k+5) root := by
  let x := reg (stage r k) 0
  have ok : (x &&& x).msb = false := by
    unfold x
    rw [BitVec.and_self,val,BitVec.msb_eq_decide,num_small (by omega)]
    exact decide_eq_false (by omega)
  let ptr := reg (stage r k) 12 + 0
  have addr : ptr = pathA + num 0 := by unfold ptr; rw [buf]; rfl
  have rd : LowArea (r.state k).cpu.external ptr 1 := by
    rw [addr]
    refine ⟨⟨by decide,by decide,?_⟩,by decide⟩
    intro i lt
    have eq : i = 0 := by omega
    subst i
    exact bf.live 0 (by decide)
  let b := memLoad (r.state k).cpu.external ptr 8
  have byte : b = keyByte xs 0 := by unfold b; rw [addr]; exact copied 0 (Nat.zero_le _)
  let y := ((b.setWidth 32).setWidth 64).setWidth 32
  have ne : ((y &&& y) == 0) = false := by
    rw [BitVec.and_self,show (y == 0) = (b == 0) from widenByte b 0,byte]
    exact beq_eq_false_iff_ne.mpr nz
  have z := beginSegment (fun _ => False) h map
  have a := z.next o i203f41 rfl trivial
  have c := a.next o i203f44 rfl rfl
  have d := c.next o i203f4a (by
    change (if (x &&& x).msb then 0x20423f#64 else 0x203f4a) = _
    rw [ok]; rfl) (areaRead rd rfl)
  have e := d.next o i203f4f rfl trivial
  have f := e.next o i203f51 rfl rfl
  refine ⟨f.dest ?_,(f.model.regs 0).trans ?_,?_,f.flow,f.map⟩
  · change (if ((y &&& y) == 0) then 0x204238#64 else 0x203f57) = _
    rw [ne]; rfl
  · exact congrArg (fun ch : Byte => (ch.setWidth 32).setWidth 64) byte
  · intro j hj
    exact (f.model.regs j).trans (ite_eq_right hj)

private theorem pathBuffer (d : Data m) : CharBuffer m pathA 256 := by
  refine ⟨by decide,by decide,?_⟩
  intro j hj
  have := locPath hj
  exact d _ (by omega) (by omega)

private theorem narrowIndex (h : i < 256) : (num i).setWidth 32 = BitVec.ofNat 32 i := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,num_small (by omega),BitVec.toNat_ofNat]

private theorem Data.move (a : Data (r.state k).cpu.external) (fl : Flow r k l P) :
    Data (r.state l).cpu.external :=
  fun z h g => fl.live z (.inl (by omega)) (a z h g)

end Spec
namespace End
open Spec

section Prologue
open Transfer
variable {who : Fin 16} {src dst : Word}

private structure PathSaved (r : KernelRun) (k l : Nat) (root ret : Word) : Prop where
  dest : Reached r l root 0x203f1d
  flow : Flow r k l (StackPart (reg (stage r k) 4))
  stack : Stack r l 17 (readStack r k ret).tail
  pos : reg (stage r l) 4 = reg (stage r k) 4 - 48
  bp : reg (stage r l) 5 = reg (stage r k) 4 - 8
  regs : ∀ j, j ≠ 4 → j ≠ 5 → reg (stage r l) j = reg (stage r k) j

private theorem savePath (o : Ordinary r) (a : Entering r k root (0x203f10) ret 23) :
    PathSaved r k (k+7) root ret := by
  have s0 := a.stack
  have h0 : Pushed r k root (0x203f10 + 1) (reg (stage r k) 4 - 8)
      (reg (stage r k) 5) :=
    push o a.dest rfl s0.free.fst 0x55
      (by unfold PushOpcode; decide) b203f10
  have s1 := s0.push h0
  have h1 := op5922 o (p := 0x203f11) h0.dest b203f11
  have s2 := s1.still h1.still (h1.other 4 (by decide))
  have h2 : Pushed r (k+2) root (0x203f14 + 2) (reg (stage r (k+2)) 4 - 8)
      (reg (stage r (k+2)) 15) :=
    pushHi o (p := 0x203f14) h1.dest rfl s2.free.fst 0x57
      (by unfold PushOpcode; decide) b203f14
  have s3 := s2.push h2
  rw [h1.other 15 (by decide),
      h0.regs 15 (by decide)] at s3
  have h3 : Pushed r (k+3) root (0x203f16 + 2) (reg (stage r (k+3)) 4 - 8)
      (reg (stage r (k+3)) 14) :=
    pushHi o (p := 0x203f16) h2.dest rfl s3.free.fst 0x56
      (by unfold PushOpcode; decide) b203f16
  have s4 := s3.push h3
  rw [h2.regs 14 (by decide),
      h1.other 14 (by decide),
      h0.regs 14 (by decide)] at s4
  have h4 : Pushed r (k+4) root (0x203f18 + 2) (reg (stage r (k+4)) 4 - 8)
      (reg (stage r (k+4)) 13) :=
    pushHi o (p := 0x203f18) h3.dest rfl s4.free.fst 0x55
      (by unfold PushOpcode; decide) b203f18
  have s5 := s4.push h4
  rw [h3.regs 13 (by decide),
      h2.regs 13 (by decide),
      h1.other 13 (by decide),
      h0.regs 13 (by decide)] at s5
  have h5 : Pushed r (k+5) root (0x203f1a + 2) (reg (stage r (k+5)) 4 - 8)
      (reg (stage r (k+5)) 12) :=
    pushHi o (p := 0x203f1a) h4.dest rfl s5.free.fst 0x54
      (by unfold PushOpcode; decide) b203f1a
  have s6 := s5.push h5
  rw [h4.regs 12 (by decide),
      h3.regs 12 (by decide),
      h2.regs 12 (by decide),
      h1.other 12 (by decide),
      h0.regs 12 (by decide)] at s6
  have h6 : Pushed r (k+6) root (0x203f1c + 1) (reg (stage r (k+6)) 4 - 8)
      (reg (stage r (k+6)) 3) :=
    push o (p := 0x203f1c) h5.dest rfl s6.free.fst 0x53
      (by unfold PushOpcode; decide) b203f1c
  have s7 := s6.push h6
  rw [h5.regs 3 (by decide),
      h4.regs 3 (by decide),
      h3.regs 3 (by decide),
      h2.regs 3 (by decide),
      h1.other 3 (by decide),
      h0.regs 3 (by decide)] at s7

  obtain ⟨p0,b1⟩ := pushAt (sp := reg (stage r k) 4) h0 (Nat.le_refl _)
  obtain ⟨p2,b3⟩ := pushAt h2 (by rw [h1.other 4 (by decide)]; exact b1 :
    (reg (stage r (k+2)) 4).toNat ≤ (reg (stage r k) 4).toNat)
  obtain ⟨p3,b4⟩ := pushAt h3 b3
  obtain ⟨p4,b5⟩ := pushAt h4 b4
  obtain ⟨p5,b6⟩ := pushAt h5 b5
  have p6 := (pushAt h6 b6).1
  have front : Flow r k (k+7) (StackPart (reg (stage r k) 4)) :=
    ((p0.trans (.plain h1.still)).trans (p2.trans p3)).trans
      ((p4.trans p5).trans p6)
  have pos : reg (stage r (k+7)) 4 = reg (stage r k) 4 - 48 := by
    rw [h6.ptr,h5.ptr,h4.ptr,h3.ptr,h2.ptr,h1.other 4 (by decide),h0.ptr]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (reg (stage r k) 4 + ·) (by decide)
  refine ⟨h6.dest,front,s7,pos,?_,?_⟩
  · rw [h6.regs 5 (by decide),h5.regs 5 (by decide),h4.regs 5 (by decide),
        h3.regs 5 (by decide),h2.regs 5 (by decide),h1.val,h0.ptr]
  · intro j hj hb
    rw [h6.regs j hj,h5.regs j hj,h4.regs j hj,h3.regs j hj,h2.regs j hj,
        h1.other j hb,h0.regs j hj]

variable {entry : Nat}

private theorem restorePath (o : Ordinary r) (h : Reached r k root 0x204243)
    (pos : reg (stage r k) 4 = reg (stage r entry) 4 - 48)
    (cells : Words (r.state k).cpu.external (reg (stage r k) 4) (readStack r entry ret).tail)
    (low : ret.toNat < 2^32) :
    Unwound r entry k (k+7) root ret (reg (stage r k) 0) := by
  have w1 := cells
  simp only [readStack,List.tail_cons] at w1
  have h1 : Popped r k root (0x204243 + 1) (reg (stage r k) 4) 3 (reg (stage r entry) 3) :=
    pop o (p := 0x204243) h rfl w1.first 0x5b (by unfold PopOpcode; decide) (by decide)
      b204243
  have w2 := w1.shift h1.below
  have h2 : Popped r (k+1) root (0x204244 + 2) (reg (stage r k) 4+8) 12 (reg (stage r entry) 12) :=
    popHi o (p := 0x204244) h1.dest h1.ptr w2.first 0x5c (by unfold PopOpcode; decide) (by decide)
      b204244
  have w3 := w2.shift h2.below
  have h3 : Popped r (k+2) root (0x204246 + 2) (reg (stage r k) 4+8+8) 13 (reg (stage r entry) 13) :=
    popHi o (p := 0x204246) h2.dest h2.ptr w3.first 0x5d (by unfold PopOpcode; decide) (by decide)
      b204246
  have w4 := w3.shift h3.below
  have h4 : Popped r (k+3) root (0x204248 + 2) (reg (stage r k) 4+8+8+8) 14 (reg (stage r entry) 14) :=
    popHi o (p := 0x204248) h3.dest h3.ptr w4.first 0x5e (by unfold PopOpcode; decide) (by decide)
      b204248
  have w5 := w4.shift h4.below
  have h5 : Popped r (k+4) root (0x20424a + 2) (reg (stage r k) 4+8+8+8+8) 15 (reg (stage r entry) 15) :=
    popHi o (p := 0x20424a) h4.dest h4.ptr w5.first 0x5f (by unfold PopOpcode; decide) (by decide)
      b20424a
  have w6 := w5.shift h5.below
  have h6 : Popped r (k+5) root (0x20424c + 1) (reg (stage r k) 4+8+8+8+8+8) 5 (reg (stage r entry) 5) :=
    pop o (p := 0x20424c) h5.dest h5.ptr w6.first 0x5d (by unfold PopOpcode; decide) (by decide)
      b20424c
  have w7 := w6.shift h6.below
  have retStep := leave o (p := 0x20424d) h6.dest h6.ptr w7.first low
    b20424d
  refine ⟨((((((h1.still.trans h2.still).trans h3.still).trans h4.still).trans h5.still).trans h6.still).trans retStep.still),retStep.dest,?_,?_,?_⟩
  · rw [retStep.val,pos]
    change reg (stage r entry) 4 - 48 + 8 + 8 + 8 + 8 + 8 + 8 + 8 = _
    rw [BitVec.sub_eq_add_neg]
    simp only [BitVec.add_assoc]
    exact congrArg (reg (stage r entry) 4 + ·) (by decide)
  · rw [retStep.other 0 (by decide),
      h6.regs 0 (by decide) (by decide),
      h5.regs 0 (by decide) (by decide),
      h4.regs 0 (by decide) (by decide),
      h3.regs 0 (by decide) (by decide),
      h2.regs 0 (by decide) (by decide),
      h1.regs 0 (by decide) (by decide)]
  · intro j good ne
    have split : ∀ j : BitVec 5, callee j → j ≠ 4 →
        j = 3 ∨ j = 5 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by decide +kernel
    rcases split j good ne with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [retStep.other 3 (by decide),
        h6.regs 3 (by decide) (by decide),
        h5.regs 3 (by decide) (by decide),
        h4.regs 3 (by decide) (by decide),
        h3.regs 3 (by decide) (by decide),
        h2.regs 3 (by decide) (by decide),
        h1.val]
    · rw [retStep.other 5 (by decide),
        h6.val]
    · rw [retStep.other 12 (by decide),
        h6.regs 12 (by decide) (by decide),
        h5.regs 12 (by decide) (by decide),
        h4.regs 12 (by decide) (by decide),
        h3.regs 12 (by decide) (by decide),
        h2.val]
    · rw [retStep.other 13 (by decide),
        h6.regs 13 (by decide) (by decide),
        h5.regs 13 (by decide) (by decide),
        h4.regs 13 (by decide) (by decide),
        h3.val]
    · rw [retStep.other 14 (by decide),
        h6.regs 14 (by decide) (by decide),
        h5.regs 14 (by decide) (by decide),
        h4.val]
    · rw [retStep.other 15 (by decide),
        h6.regs 15 (by decide) (by decide),
        h5.val]

variable {v : View}

private structure Line (r : KernelRun) (k l : Nat) (root sp : Word) (v : View) : Prop where
  atPC : Reached r l root v.pc
  matchesView : Mirrors r l v
  flow : Flow r k l (StackPart sp)
  mapped : Direct.Mapped r l root
  limit : sp.toNat < 0x1600000

private theorem Line.next (h : Line r k l root sp v) (o : Ordinary r)
    (i : Site) (pc : v.pc = i.pc) (valid : i.guard v (StackPart sp)) :
    Line r k (l+1) root sp (i.step v) := by
  have d := i.sound o (pc ▸ h.atPC) h.mapped h.matchesView valid
  refine ⟨d.1,d.2.1,h.flow.trans d.2.2,d.2.2.mapped h.mapped ?_,h.limit⟩
  intro x inT st
  have := h.limit
  have lo : 0x1a00000 ≤ x.toNat := inT.1
  exact Nat.not_lt_of_ge (by omega) st.2

private theorem stackHigh (h : Flow r k l (StackPart sp))
    (lim : sp.toNat ≤ 0x1600000) : High (r.state l).cpu.external (r.state k).cpu.external := by
  intro x hx
  apply h.frame _ (.inr hx)
  intro bad
  have := bad.2
  unfold remoteByte at hx
  omega

private theorem shiftStack {m : Ram} (room : Space m sp 17) :
    Cell m (sp-40) ∧ Space m (sp-56) 10 := by
  have a := room.rest.rest.rest.rest.fst
  have b := room.rest.rest.rest.rest.rest.rest.rest
  have eq1 : sp-8-8-8-8-8 = sp-40 := by
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have eq2 : sp-8-8-8-8-8-8-8 = sp-56 := by
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  exact ⟨eq1 ▸ a,eq2 ▸ b⟩

private structure Started (r : KernelRun) (entry k l : Nat) (root ret : Word)
    (who : Fin 16) (src dst : Word) : Prop where
  callSite : AtCall r l root 0x205db0 0x203f41 (reg (stage r k) 4 - 56 - 8)
    (Roles.procAddr who) dst src (num 256)
  room : Space (r.state l).cpu.external (reg (stage r k) 4 - 56 - 8) 9
  flow : Flow r k l (StackPart (reg (stage r k) 4))
  destPtr : reg (stage r l) 12 = dst
  words : Words (r.state l).cpu.external (reg (stage r k) 4) (readStack r entry ret).tail

  framePtr : reg (stage r l) 5 = reg (stage r entry) 4 - 8
  leafPtr : reg (stage r l) 3 = reg (stage r entry) 9
  idxPtr : reg (stage r l) 14 = reg (stage r entry) 8
  dirPtr : reg (stage r l) 15 = reg (stage r entry) 1
  whoPtr : memLoad (r.state l).cpu.external (reg (stage r k) 4 - 40) 64 = Roles.procAddr who

private theorem startPath (o : Ordinary r) (h : PathSaved r entry k root ret)
    (map : Direct.Mapped r k root)
    (proc : reg (stage r entry) 7 = Roles.procAddr who)
    (fromUser : reg (stage r entry) 6 = src) (toBuf : reg (stage r entry) 2 = dst) :
    Started r entry k (k+10) root ret who src dst := by
  let top := reg (stage r k) 4
  have bd : top.toNat < 0x1600000 := by
    have hi : top.toNat + 8 ≤ 0x1600000 := h.stack.words.first.hi
    omega
  have a : Line r k k root top (Code.initial r k 0x203f1d) :=
    ⟨h.dest,beginView,.refl,map,bd⟩
  have a1 := a.next o i203f1d rfl trivial
  have a2 := a1.next o i203f21 rfl trivial
  have a3 := a2.next o i203f24 rfl trivial
  have a4 := a3.next o i203f27 rfl trivial
  have a5 := a4.next o i203f2a rfl trivial
  have a6 := a5.next o i203f2d rfl trivial
  have a7 := a6.next o i203f30 rfl trivial
  obtain ⟨slot,room⟩ := shiftStack h.stack.free
  have loc : reg (stage r k) 5 + 0xffffffffffffffb0 = top - 40 := by
    unfold top
    rw [h.bp,h.pos]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (reg (stage r entry) 4 + ·) (by decide)
  have a8 := a7.next o i203f35 rfl (by
    change WritableBytes _ (reg (stage r k) 5 + 0xffffffffffffffb0)
      8 (StackPart top)
    rw [loc]
    refine ⟨slot.writable.toBacked,slot.hi,?_⟩
    intro i hi
    have slotLo : 0x1200000 ≤ (top-40).toNat := slot.lo
    have lo : 0x1200000 ≤ top.toNat := h.stack.words.first.lo
    have eq : (top - 40).toNat = top.toNat - 40 := sub_word_toNat (by change 40 ≤ top.toNat; omega)
    exact ⟨by rw [Pipes.small_add (by omega)]; omega,by rw [Pipes.small_add (by omega)]; omega⟩)
  have a9 := a8.next o i203f39 rfl trivial
  have pos : reg (stage r (k+9)) 4 = top - 56 := a9.matchesView.regs 4
  have reach : Reached r (k+9) root 0x203f3c := a9.atPC
  have c : Pushed r (k+9) root 0x205db0 (top - 56 - 8) 0x203f41 :=
    call o reach (by rw [pos]) (a9.flow.cell room.fst) 0x1e6f b203f3c (by decide)
  have low : 0x1200000 ≤ top.toNat := h.stack.words.first.lo
  have sub : (top - 56).toNat = top.toNat - 56 := sub_word_toNat (by change 56 ≤ top.toNat; omega)
  have fl := a9.flow.trans (Flow.push c (by have : (top-56-8).toNat + 8 ≤ (top-56).toNat := sub8Bound room.fst; omega))
  have r12 : reg (stage r (k+9)) 12 = reg (stage r k) 2 := a9.matchesView.regs 12
  have rsi : reg (stage r (k+9)) 6 = reg (stage r k) 2 := a9.matchesView.regs 6
  have rdx : reg (stage r (k+9)) 2 = reg (stage r k) 6 := a9.matchesView.regs 2
  have rdi : reg (stage r (k+9)) 7 = reg (stage r k) 7 := a9.matchesView.regs 7
  have rcx : reg (stage r (k+9)) 1 = num 256 := a9.matchesView.regs 1
  refine ⟨⟨c.dest,c.ptr,fl.cell room.fst,c.top,?_,?_,?_,?_⟩,
    flowSpace fl room.rest,fl,?_,h.stack.words.above ?_,?_,?_,?_,?_,?_⟩
  · rw [c.regs 7 (by decide),rdi,h.regs 7 (by decide) (by decide),proc]
  · rw [c.regs 6 (by decide),rsi,h.regs 2 (by decide) (by decide),toBuf]
  · rw [c.regs 2 (by decide),rdx,h.regs 6 (by decide) (by decide),fromUser]
  · rw [c.regs 1 (by decide),rcx]
  · rw [c.regs 12 (by decide),r12,h.regs 2 (by decide) (by decide),toBuf]
  · intro x hx hi
    exact fl.frame _ (.inl hi) (fun bad => Nat.not_lt_of_ge hx bad.2)

  · rw [c.regs 5 (by decide),a9.matchesView.regs]; exact h.bp
  · rw [c.regs 3 (by decide),a9.matchesView.regs]; exact h.regs 9 (by decide) (by decide)
  · rw [c.regs 14 (by decide),a9.matchesView.regs]; exact h.regs 8 (by decide) (by decide)
  · rw [c.regs 15 (by decide),a9.matchesView.regs]; exact h.regs 1 (by decide) (by decide)
  · have pushOnly := Flow.push c (sub8Bound room.fst)
    have wlo : (top-40).toNat = top.toNat - 40 := sub_word_toNat (by change 40 ≤ top.toNat; omega)
    have hi := slot.hi
    change memLoad _ (top-40) 64 = _
    rw [flowMemLoadEq pushOnly (top-40) 64 hi (by
      intro i li bad
      have hf := Pipes.small_add (a := top-40) (i := i) (by omega)
      have lt : (top-40 + BitVec.ofNat 64 i).toNat < (top-56).toNat := bad.2
      omega)]
    have eq : memLoad (r.state (k+9)).cpu.external (top-40) 64 =
        memLoad (memStore (r.state k).cpu.external (reg (stage r k) 5 + 0xffffffffffffffb0)
          (reg (stage r k) 7)) (top-40) 64 := by
      apply memLoad_eq_of_bytes
      intro i li
      exact a9.matchesView.mem _ (.inl (by rw [Pipes.small_add (by omega)]; omega))
    rw [eq,loc,memLoad_memStore _ _ (by decide) (by decide),h.regs 7 (by decide) (by decide),proc]
private theorem replyTransport {m m' out : Ram} {count : Nat} {rv : Word}
    (pg : CharPages m who src 256) (hi : High m' m)
    (rep : StringReply m' out who src dst 256 count rv) :
    StringReply m out who src dst 256 count rv := by
  have pf {i : Nat} (h : Prefix m' out who src dst i) (bound : i ≤ 256) :
      Prefix m out who src dst i := by
    intro j lt
    rw [←pg.same hi (i := j) (by omega)]
    exact h j lt
  cases rep with
  | done lt prefix' e z => exact .done lt (pf prefix' (by omega)) ((pg.same hi lt).symm.trans e) z
  | fault lt prefix' e => exact .fault lt (pf prefix' (by omega)) ((pg.same hi lt).symm.trans e)
  | exhausted prefix' => exact .exhausted (pf prefix' (by omega))

private structure Loaded (r : KernelRun) (entry l : Nat) (root ret : Word)
    (who : Fin 16) (src dst : Word) (count : Nat) : Prop extends Copied r entry l root ret who src dst count where
  framePtr : reg (stage r l) 5 = reg (stage r entry) 4 - 8
  leafPtr : reg (stage r l) 3 = reg (stage r entry) 9
  idxPtr : reg (stage r l) 14 = reg (stage r entry) 8
  dirPtr : reg (stage r l) 15 = reg (stage r entry) 1
  whoPtr : memLoad (r.state l).cpu.external (reg (stage r entry) 4 - 48 - 40) 64 = Roles.procAddr who
private theorem loadPath (o : Ordinary r) (h : Entering r k root 0x203f10 ret 23)
    (map : Direct.Mapped r k root) (proc : reg (stage r k) 7 = Roles.procAddr who)
    (fromUser : reg (stage r k) 6 = src) (toBuf : reg (stage r k) 2 = dst)
    (pg : CharPages (r.state k).cpu.external who src 256)
    (bf : CharBuffer (r.state k).cpu.external dst 256) :
    ∃ l count, count ≤ 256 ∧ Loaded r k l root ret who src dst count := by
  let sp := reg (stage r k) 4
  have lim : sp.toNat + 8 ≤ 0x1600000 := h.stack.words.first.hi
  have lo : 0x1200000 ≤ sp.toNat := h.stack.words.first.lo
  have sep (x : Word) (t : TableBytes c6iMetalLayout x) : ¬ StackPart sp x := by
    have low : 0x1a00000 ≤ x.toNat := t.1
    exact fun bad => Nat.not_lt_of_ge (by omega) bad.2
  have a := savePath o h
  have b := startPath o a (a.flow.mapped map sep) proc fromUser toBuf
  let fs := reg (stage r (k+7)) 4
  have sub : fs.toNat = sp.toNat - 48 := by
    unfold fs
    rw [a.pos]
    exact sub_word_toNat (by change 48 ≤ sp.toNat; omega)
  have pre : Flow r k (k+17) (StackPart sp) :=
    a.flow.trans (b.flow.allow (by
      intro x hx
      have ht : x.toNat < fs.toNat := hx.2
      exact ⟨hx.1,by change x.toNat < sp.toNat; omega⟩))
  have hi := stackHigh pre (by omega)
  have pages := pg.move (fun x hx =>
    pre.frame x (.inl (by omega)) (fun bad => Nat.not_lt_of_ge (by have := bad.1; omega) hx)) hi
  obtain ⟨l,count,bd,z,rep⟩ := copy_str_from_user o b.callSite (by decide) b.room
    (pre.mapped map sep) pages (bf.move pre)
  have off : (fs-56).toNat = fs.toNat - 56 := sub_word_toNat (by change 56 ≤ fs.toNat; omega)
  have sub' : (fs-56-8).toNat = (fs-56).toNat - 8 := sub8_toNat (by omega)
  have space : (fs-56-8).toNat ≤ fs.toNat := by omega
  refine ⟨l,count,bd,⟨z.dest,?_,replyTransport pg hi rep,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · apply (pre.allow (Q := StrMask sp dst count) (fun x a => .inl a)).trans
    apply z.flow.allow
    rintro x (hs|hr)
    · have lt : x.toNat < (fs-56-8).toNat := hs.2
      exact .inl ⟨hs.1,by omega⟩
    · exact .inr hr
  · rw [z.rsp,BitVec.sub_add_cancel,a.pos]
  · exact (z.callee 12 (by decide) (by decide)).trans b.destPtr
  · rw [←a.pos]
    apply b.words.above
    intro x hx hn
    have low : fs.toNat ≤ x.toNat := hx
    have bottom : 0x1200000 ≤ fs.toNat := a.stack.words.first.lo
    apply z.flow.frame _ (.inl hn)
    rintro (hs|hr)
    · have lt : x.toNat < (fs-56-8).toNat := hs.2
      omega
    · have := bf.hi
      unfold RangeMask at hr
      omega

  · exact (z.callee 5 (by decide) (by decide)).trans b.framePtr
  · exact (z.callee 3 (by decide) (by decide)).trans b.leafPtr
  · exact (z.callee 14 (by decide) (by decide)).trans b.idxPtr
  · exact (z.callee 15 (by decide) (by decide)).trans b.dirPtr
  · rw [←a.pos]
    have low : 0x1200000 ≤ fs.toNat := a.stack.words.first.lo
    have eq : (fs-40).toNat = fs.toNat - 40 := sub_word_toNat (by change 40 ≤ fs.toNat; omega)
    refine (flowMemLoadEq z.flow (fs-40) 64 (by omega) ?_).trans b.whoPtr
    intro j hj
    have := Pipes.small_add (a := fs-40) (i := j) (by omega)
    rintro (hs|hr)
    · have h : (fs-40 + BitVec.ofNat 64 j).toNat < (fs-56-8).toNat := hs.2
      omega
    have deep : 0x1200000 ≤ (fs-56-8).toNat := b.callSite.cell.lo
    have := bf.hi
    unfold RangeMask at hr
    omega

end Prologue
variable {s t u : View} {m m' : Ram} {i n : Nat} {x y : Word}
variable {xs : Spec.Bytes} {src dst : Word} {who : Fin 16}

set_option maxHeartbeats 400000

private def Realized (s : View) : Prop :=
  ∃ r k root, Ordinary r ∧ Reached r k root s.pc ∧
    Direct.Mapped r k root ∧ Mirrors r k s

private structure Effect (P : Word → Prop) (s t : View) : Prop where
  real : Realized t
  live : ∀ x : Word, x.toNat < 0x1600000 → (s.ram[x]?).isSome → (t.ram[x]?).isSome
  frame : ∀ x : Word, x.toNat < 0x1600000 → ¬P x → t.ram[x]? = s.ram[x]?

private theorem effect (h : Realized s) (f : Steps P s t) : Effect P s t := by
  obtain ⟨r,k,root,o,a,b,z⟩ := h
  obtain ⟨l,w⟩ := f.run o a b z
  refine ⟨⟨_,_,_,o,w.reach,w.map,w.model⟩,?_,?_⟩
  · intro x hx live
    rw [← w.model.mem x (.inl hx)]
    exact w.flow.live _ (.inl hx) (by rw [z.mem x (.inl hx)]; exact live)
  · intro x hx off
    rw [← w.model.mem x (.inl hx),← z.mem x (.inl hx)]
    exact w.flow.frame _ (.inl hx) off

private theorem Effect.load (f : Effect P s t) (a : Word) (bits : Nat)
    (h : a.toNat + bits/8 ≤ 0x1600000)
    (off : ∀ x : Word, a.toNat ≤ x.toNat → x.toNat < a.toNat + bits/8 → ¬ P x) :
    memLoad t.ram a bits = memLoad s.ram a bits := by
  apply memLoad_eq_of_bytes
  intro i hi
  have := Pipes.small_add (a := a) (i := i) (by omega)
  exact f.frame _ (by omega) (off _ (by omega) (by omega))

def SameTables (m m' : Ram) := ∀ x, InTables x → m'[x]? = m[x]?

private theorem SameTables.get (h : SameTables m m') (a : Word) (bits : Nat)
    (lo : 0x20d210 ≤ a.toNat) (hi : a.toNat + bits/8 ≤ 0x629300) :
    memLoad m' a bits = memLoad m a bits := by
  apply memLoad_eq_of_bytes
  intro j hj
  have := Pipes.small_add (a := a) (i := j) (by omega)
  exact h _ ⟨by omega,by omega⟩

private theorem procNat (who : Fin 16) :
    (Roles.procAddr who).toNat = 0x20d210 + who.val * 912 := by
  unfold Roles.procAddr
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

private theorem SameTables.proc (h : SameTables m m') (who : Fin 16) (j : Nat) (l : j ≤ 0x38c) :
    memLoad m' (Roles.procAddr who + num j) 32 = memLoad m (Roles.procAddr who + num j) 32 := by
  have := procNat who
  have := displaced (Roles.procAddr who) j (by omega)
  exact h.get _ _ (by omega) (by omega)

private theorem SameTables.node (h : SameTables m m') (lt : i < 256) (j bits : Nat)
    (l : j + bits/8 ≤ 0x2068) :
    memLoad m' (base i + num j) bits = memLoad m (base i + num j) bits := by
  have := baseNat lt
  have := displaced (base i) j (by omega)
  exact h.get _ _ (by omega) (by omega)

private theorem SameTables.check (h : SameTables m m') (who : Fin 16) (l : i < 256) :
    checkDir m' who i = checkDir m who i := by
  have mo : mode m' i = mode m i := h.node l 16 32 (by decide)
  have ow : Spec.owner m' i = Spec.owner m i := h.node l 20 32 (by decide)
  have whoEq : uid m' who = uid m who := h.proc who 0x2bc (by decide)
  rw [checkDir,mo,ow,whoEq]; rfl

private theorem SameTables.child (h : SameTables m m') (d : Dword) (short : xs.length ≤ 60) :
    childSlot m' d xs = childSlot m d xs := by
  have tests (j : Nat) (lt : j < 256) :
      (isChild m' d j && spells m' j xs) = (isChild m d j && spells m j xs) := by
    have eq : ino m' j = ino m j := by
      have := baseNat lt
      exact h.get _ _ (by omega) (by omega)
    have lk : links m' j = links m j := h.node lt 28 32 (by decide)
    have pa : parent m' j = parent m j := h.node lt 24 32 (by decide)
    unfold isChild
    rw [eq,lk,pa]
    suffices spells m' j xs = spells m j xs by rw [this]
    have b := baseNat lt
    have e : (name j).toNat = (base j).toNat + 40 := displaced _ 40 (by omega)
    have char (k : Nat) (hk : k ≤ xs.length) : atByte m' (name j) k = atByte m (name j) k := by
      have := displaced (name j) k (by omega)
      exact h.get _ _ (by omega) (by omega)
    rw [Bool.eq_iff_iff]
    simp only [spells,List.all_eq_true,List.mem_range,Nat.lt_succ_iff]
    exact ⟨fun f k hk => by rw [← char k hk]; exact f k hk,
      fun f k hk => by rw [char k hk]; exact f k hk⟩
  suffices ∀ n j, j+n ≤ 256 →
      seek (fun t => isChild m' d t && spells m' t xs) j n =
      seek (fun t => isChild m d t && spells m t xs) j n from this 255 1 (by decide)
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro j bound
    rw [seek,seek,tests j (by omega),ih (j+1) (by omega)]

private def during (sp : Word) (x : Word) := leafWrites x ∨ LookupWrites sp x
private def locals (sp : Word) (x : Word) :=
  leafWrites x ∨ (sp.toNat - 16 ≤ x.toNat ∧ x.toNat < sp.toNat + 56)
private def actions (sp p q : Word) (x : Word) := locals sp x ∨ OutputSlots p q x

private theorem widen (sp p q : Word) (x : Word) (h : during sp x) : actions sp p q x := by
  left
  rcases h with h|h
  · exact .inl h
  right
  unfold LookupWrites ScanWrites at h
  omega

structure Outputs (m : Ram) (sp p q : Word) : Prop where
  dir : LowArea m p 4
  idx : LowArea m q 4
  dirLo : sp.toNat + 112 ≤ p.toNat
  idxLo : sp.toNat + 112 ≤ q.toNat
  apart : p.toNat + 4 ≤ q.toNat ∨ q.toNat + 4 ≤ p.toNat

private theorem Outputs.move (a : Outputs s.ram sp p q) (f : Effect P s t) :
    Outputs t.ram sp p q := by
  have live (x : Word) (b : LowArea s.ram x 4) : LowArea t.ram x 4 := by
    refine ⟨⟨b.1.lo,b.1.hi,?_⟩,b.2⟩
    intro j hj
    have := b.2
    exact f.live _ (by rw [b.1.addr hj]; omega) (b.1.live j hj)
  exact ⟨live p a.dir,live q a.idx,a.dirLo,a.idxLo,a.apart⟩

private structure Context (m : Ram) (who : Fin 16) (sp p q : Word) (xs : Spec.Bytes) (s : View) : Prop where
  real : Realized s
  w : Workspace s.ram sp
  out : Outputs s.ram sp p q
  eq : SameTables m s.ram
  bytes : HoldsName s.ram pathA xs
  fit : xs.length < 256
  nz : ∀ j < xs.length, keyByte xs j ≠ 0
  leaf : memLoad s.ram (sp + num 8) 64 = leafA
  proc : memLoad s.ram (sp + num 16) 64 = Roles.procAddr who
  idx : memLoad s.ram (sp + num 32) 64 = q
  dir : memLoad s.ram (sp + num 40) 64 = p

private theorem Context.move (h : Context m who sp p q xs s) (z : Steps (during sp) s t) :
    Context m who sp p q xs t := by
  have f := effect h.real z
  have low := h.w.low
  have high := h.w.high
  have fit := h.fit
  have off (x : Word) (lo : x.toNat < 0x629400) : ¬during sp x := by
    unfold during leafWrites RangeMask LookupWrites ScanWrites
    have : leafA.toNat = 0x629400 := rfl
    omega
  have localEq (j : Nat) (ok : j = 8 ∨ j = 16 ∨ j = 32 ∨ j = 40) :
      memLoad t.ram (sp + num j) 64 = memLoad s.ram (sp + num j) 64 := by
    have := displaced sp j (by omega)
    apply f.load _ _ (by omega)
    intro x l u
    unfold during leafWrites RangeMask LookupWrites ScanWrites
    have : leafA.toNat = 0x629400 := rfl
    omega
  refine ⟨f.real,⟨fun x a b => f.live x (by omega) (h.w.data x a b),low,high,
    fun x a b => f.live x (by omega) (h.w.stack x a b)⟩,h.out.move f,?_,?_,fit,h.nz,
    (localEq 8 (by decide)).trans h.leaf,(localEq 16 (by decide)).trans h.proc,
    (localEq 32 (by decide)).trans h.idx,(localEq 40 (by decide)).trans h.dir⟩
  · intro x hx
    have := hx.2
    exact (f.frame x (by omega) (off x (by omega))).trans (h.eq _ hx)
  · intro j hj
    have := locPath (i := j) (by omega)
    exact (f.load _ _ (by omega) (fun x _ b => off x (by omega))).trans (h.bytes _ hj)

private structure Kept (sp p q : Word) (s : View) : Prop where
  ptr : s.g 4 = sp
  bp : s.g 5 = sp + 96
  buf : s.g 12 = pathA
  leaf : s.g 3 = leafA
  dir : s.g 15 = p
  idx : s.g 14 = q

private structure Cursor (sp p q : Word) (i j : Nat) (s : View) : Prop extends Kept sp p q s where
  cur : (s.g 8).setWidth 32 = BitVec.ofNat 32 i
  pos : s.g 13 = num j

variable {j b : Nat} {pre ys part post : Spec.Bytes}

private structure Front (m : Ram) (i j : Nat) (ys : Spec.Bytes) : Prop where
  le : i ≤ j
  lt : j < 256
  slash : ∀ k, i ≤ k → k < j → atByte m pathA k = 0x2f
  stop : atByte m pathA j ≠ 0x2f
  nul : atByte m pathA j = 0 ↔ (components ys).isEmpty = true

private theorem Front.tail (h : Front m i j ys) (l : i < j) : Front m (i+1) j ys :=
  ⟨l,h.lt,fun k a b => h.slash k (by omega) b,h.stop,h.nul⟩

private theorem cut (ys : Spec.Bytes) :
    ∃ part post : Spec.Bytes, ys = part ++ post ∧ 0x2f ∉ part ∧
      (post = [] ∨ ∃ zs, post = 0x2f :: zs) := by
  induction ys with
  | nil => exact ⟨[],[],rfl,by simp,.inl rfl⟩
  | cons a ys ih =>
    by_cases e : a = 0x2f
    · subst a; exact ⟨[],_,rfl,by simp,.inr ⟨ys,rfl⟩⟩
    obtain ⟨part,post,h,miss,stop⟩ := ih
    exact ⟨a::part,post,by rw [h]; rfl,fun k => (List.mem_cons.mp k).elim (Ne.symm e) miss,stop⟩

private theorem compSlash (ys : Spec.Bytes) : components (0x2f :: ys) = components ys := by
  unfold components
  rw [List.splitOn_cons_eq_ite_modifyHead]
  simp

private theorem compCut (ne : part ≠ []) (miss : 0x2f ∉ part)
    (stop : post = [] ∨ ∃ zs, post = 0x2f :: zs) :
    components (part ++ post) = part :: components post := by
  rcases stop with rfl|⟨zs,rfl⟩
  · rw [List.append_nil,components,List.splitOn_eq_singleton miss]; simp [components,ne]
  rw [compSlash]
  unfold components
  rw [List.splitOn_append_cons_self_of_not_mem miss]
  simp [ne]

private theorem front (c : Context m who sp p q xs s) (split : xs = pre ++ ys) :
    ∃ mid tail : Spec.Bytes, xs = mid ++ tail ∧ components ys = components tail ∧
      Front s.ram pre.length mid.length ys ∧
      (tail = [] ∨ ∃ part post : Spec.Bytes, tail = part ++ post ∧ part ≠ [] ∧
        0x2f ∉ part ∧ (post = [] ∨ ∃ zs, post = 0x2f :: zs)) := by
  induction ys generalizing pre with
  | nil =>
    rw [List.append_nil] at split
    subst xs
    have zero : atByte s.ram pathA pre.length = 0 := (c.bytes _ (Nat.le_refl _)).trans (keyEnd pre)
    exact ⟨pre,[],by simp,rfl,⟨Nat.le_refl _,c.fit,by intros; omega,by rw [zero]; decide,
      ⟨fun _ => rfl,fun _ => zero⟩⟩,.inl rfl⟩
  | cons a ys ih =>
    have lt := c.fit
    rw [split,List.length_append,List.length_cons] at lt
    have ch : keyByte xs pre.length = a := by
      rw [split,keyByte,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
      rfl
    have here := (c.bytes pre.length (by rw [split,List.length_append]; omega)).trans ch
    by_cases e : a = 0x2f
    · rw [e] at split here ⊢
      obtain ⟨mid,tail,h,eq,f,shape⟩ := ih (pre := pre ++ [0x2f]) (by rw [split,List.append_assoc]; rfl)
      have le := f.le
      simp only [List.length_append,List.length_cons,List.length_nil] at le
      rw [compSlash] 
      refine ⟨mid,tail,h,eq,⟨by omega,f.lt,?_,f.stop,?_⟩,shape⟩
      · intro k l u
        by_cases he : k = pre.length
        · exact he.symm ▸ here
        exact f.slash k (by simp; omega) u
      · rw [compSlash]; exact f.nul
    obtain ⟨part,post,h,miss,stop⟩ := cut (a::ys)
    have ne : part ≠ [] := by
      intro bad
      subst part
      rw [List.nil_append] at h
      subst post
      rcases stop with eq|⟨zs,eq⟩
      · contradiction
      exact e (List.cons.inj eq).1
    have nz := c.nz pre.length (by rw [split,List.length_append,List.length_cons]; omega)
    refine ⟨pre,_,split,rfl,⟨Nat.le_refl _,by omega,by intros; omega,by rw [here]; exact e,?_⟩,
      .inr ⟨part,post,h,ne,miss,stop⟩⟩
    rw [here,h,compCut ne miss stop]
    exact ⟨fun bad => False.elim (nz (ch.trans bad)),fun bad => by contradiction⟩

private theorem within (e : x = num i) (l : i < 256) :
    condHolds 7 (cmpSpec (x.setWidth 32) 0xff#32) = false := by
  rw [e,narrowIndex l,condHolds_7,cmpSpec_ZF,Refine.cmpSpec_CF]
  have lt : (BitVec.ofNat 32 i).toNat ≤ (0xff#32).toNat := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact Nat.le_of_lt_succ l
  rcases Nat.lt_or_eq_of_le lt with lt|eq
  · rw [decide_eq_true lt]; rfl
  · rw [BitVec.eq_of_toNat_eq eq]; rfl

private theorem addZero (x : Word) : x + 0 = x := by simp

private theorem pathRead (d : Data s.ram) (buf : s.g 12 = pathA) (pos : x = num i)
    (l : i < 256) : Readable s (s.g 12 + (x <<< 0) + 0) 1 := by
  have := locPath l
  rw [buf,pos,BitVec.shiftLeft_zero,addZero]
  exact d.rd rfl (by omega) (by omega)

private theorem chEq (buf : s.g 12 = pathA) (pos : x = num i) :
    memLoad s.ram (s.g 12 + (x <<< 0) + 0) 8 = atByte s.ram pathA i := by
  rw [buf,pos,BitVec.shiftLeft_zero,addZero]; rfl

private theorem skipLeading {i : Nat} {s : View} (pc : s.pc = 0x203fb0) (d : Data s.ram)
    (buf : s.g 12 = pathA) (pos : s.g 1 = num i) (f : Front s.ram i j ys) (P : Word → Prop) :
    ∃ t, Steps P s t ∧ t.pc = 0x203fc8 ∧ t.ram = s.ram ∧ t.g 1 = num j ∧
      ∀ a, a ≠ 1 → t.g a = s.g a := by
  have le := f.le
  have fit := f.lt
  have z := Steps.refl P s
  have a := z.next i203fb0 pc (pathRead d buf pos (by omega))
  have b := a.next i203fb5 rfl rfl
  have branch : (i203fb5.step (i203fb0.step s)).pc =
      (if atByte s.ram pathA i = 0x2f then 0x203fb7 else 0x203fc8) := by
    change (if !(condHolds 4 (cmpSpec (memLoad s.ram (s.g 12 + (s.g 1 <<< 0) + 0) 8)
      0x2f#8)) then 0x203fc8#64 else 0x203fb7) = _
    rw [chEq buf pos,condHolds_4,cmpSpec_ZF]
    simp
  by_cases e : i = j
  · subst i
    exact ⟨_,b,branch.trans (ite_eq_right f.stop),rfl,pos,fun _ _ => rfl⟩
  have c := b.next i203fb7 (branch.trans (ite_eq_left (f.slash _ (Nat.le_refl _) (by omega)))) trivial
  have u := c.next i203fba rfl trivial
  have y := u.next i203fc1 rfl rfl
  have inc : s.g 1 + 1 = num (i+1) := by rw [pos,num_inc]
  have pc' : (if !(condHolds 4 (cmpSpec (s.g 1 + 1) 0x100#64))
      then 0x203fb0#64 else 0x203fc3) = 0x203fb0 := by
    rw [inc,condHolds_4,cmpSpec_ZF]
    simp
    intro bad
    have eq := congrArg BitVec.toNat bad
    rw [num_small (by omega)] at eq
    change i+1 = 256 at eq
    omega
  obtain ⟨t,g,dest,mem,idx,regEq⟩ := skipLeading
    (s := i203fc1.step (i203fba.step (i203fb7.step (i203fb5.step (i203fb0.step s)))))
    pc' d buf inc (f.tail (by omega)) P
  refine ⟨_,y.trans g,dest,mem,idx,?_⟩
  intro k hk
  exact (regEq k hk).trans (show put s.g 1 (s.g 1 + 1) k = s.g k from ite_eq_right hk)
termination_by j-i

private theorem lookAhead {i : Nat} {s : View} (pc : s.pc = 0x204050) (d : Data s.ram)
    (buf : s.g 12 = pathA) (pos : s.g 0 = num i) (f : Front s.ram i j ys) (P : Word → Prop) :
    ∃ t, Steps P s t ∧ t.pc = 0x204066 ∧ t.ram = s.ram ∧ t.g 0 = num j ∧
      ∀ a, a ≠ 0 → t.g a = s.g a := by
  have le := f.le
  have fit := f.lt
  have z := Steps.refl P s
  have a := z.next i204050 pc (pathRead d buf pos (by omega))
  have b := a.next i204055 rfl rfl
  have branch : (i204055.step (i204050.step s)).pc =
      (if atByte s.ram pathA i = 0x2f then 0x204057 else 0x204066) := by
    change (if !(condHolds 4 (cmpSpec (memLoad s.ram (s.g 12 + (s.g 0 <<< 0) + 0) 8)
      0x2f#8)) then 0x204066#64 else 0x204057) = _
    rw [chEq buf pos,condHolds_4,cmpSpec_ZF]
    simp
  by_cases e : i = j
  · subst i
    exact ⟨_,b,branch.trans (ite_eq_right f.stop),rfl,pos,fun _ _ => rfl⟩
  have c := b.next i204057 (branch.trans (ite_eq_left (f.slash _ (Nat.le_refl _) (by omega)))) trivial
  have u := c.next i20405a rfl trivial
  have y := u.next i20405f rfl rfl
  have inc : s.g 0 + 1 = num (i+1) := by rw [pos,num_inc]
  have pc' : (if !(condHolds 4 (cmpSpec ((s.g 0 + 1).setWidth 32) 0x100#32))
      then 0x204050#64 else 0x204061) = 0x204050 := by
    rw [inc,narrowIndex (by omega),condHolds_4,cmpSpec_ZF]
    simp
    intro bad
    have eq := congrArg BitVec.toNat bad
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at eq
    change i+1 = 256 at eq
    omega
  obtain ⟨t,g,dest,mem,idx,regEq⟩ := lookAhead
    (s := i20405f.step (i20405a.step (i204057.step (i204055.step (i204050.step s)))))
    pc' d buf inc (f.tail (by omega)) P
  refine ⟨_,y.trans g,dest,mem,idx,?_⟩
  intro k hk
  exact (regEq k hk).trans (show put s.g 0 (s.g 0 + 1) k = s.g k from ite_eq_right hk)
termination_by j-i

private theorem Front.flag (h : Front m i j ys) : (atByte m pathA j == 0#8) = (components ys).isEmpty := by
  rw [Bool.eq_iff_iff,beq_iff_eq]; exact h.nul

private theorem enterPart (pc : s.pc = 0x203f99) (d : Data s.ram)
    (reg : Cursor sp p q i b s) (f : Front s.ram b j ys) (P : Word → Prop) :
    ∃ t, Steps P s t ∧ t.ram = s.ram ∧ Cursor sp p q i j t ∧
      ((t.pc = 0x20421b ∧ (components ys).isEmpty = true) ∨
       (t.pc = 0x203ff0 ∧ (components ys).isEmpty = false ∧ PartRegs t j 0)) := by
  have lt := f.lt
  have le := f.le
  have a := (Steps.refl P s).next i203f99 pc trivial
  have z := a.next i203fa0 rfl rfl
  have h := z.next i203fa6 (by
    change (if condHolds 7 (cmpSpec ((s.g 13).setWidth 32) 0xff#32) then 0x20421b#64 else 0x203fa6) = _
    rw [within reg.pos (by omega)]; rfl) trivial
  have u := h.next i203fa9 rfl trivial
  have pos : ((s.g 13).setWidth 32).setWidth 64 = num b := by
    rw [reg.pos,trimIndex (by omega)]
  obtain ⟨t,v,dest,mem,idx,g⟩ := skipLeading
    (s := i203fa9.step (i203fa6.step (i203fa0.step (i203f99.step s)))) rfl d reg.buf pos f P
  change t.ram = s.ram at mem
  have w := u.trans v
  have buf := (g 12 (by decide)).trans reg.buf
  have b1 := w.next i203fc8 dest trivial
  have b2 := b1.next i203fce rfl rfl
  have b3 := b2.next i203fd4 (by
    change (if condHolds 7 (cmpSpec ((t.g 1).setWidth 32) 0xff#32) then 0x20421b#64 else 0x203fd4) = _
    rw [within idx lt]; rfl) trivial
  have jx : ((t.g 1).setWidth 32).setWidth 64 = num j := by rw [idx,trimIndex lt]
  have b4 := b3.next i203fd7 rfl (by have rd := pathRead (s := t) (mem.symm ▸ d) buf jx lt; exact ⟨rd.backed,rd.covered⟩)
  have b5 := b4.next i203fdc rfl rfl
  have br : (if condHolds 4 (cmpSpec (memLoad t.ram (t.g 12 + ((((t.g 1).setWidth 32).setWidth 64) <<< 0) + 0) 8)
      0#8) then 0x20421b#64 else 0x203fe2) =
      if (components ys).isEmpty then 0x20421b else 0x203fe2 := by
    rw [chEq (s := t) buf jx,mem,condHolds_4,cmpSpec_ZF,f.flag]; rfl
  have kept : Kept sp p q t :=
    ⟨(g 4 (by decide)).trans reg.ptr,(g 5 (by decide)).trans reg.bp,buf,
      (g 3 (by decide)).trans reg.leaf,(g 15 (by decide)).trans reg.dir,(g 14 (by decide)).trans reg.idx⟩
  have cur : (t.g 8).setWidth 32 = BitVec.ofNat 32 i := by rw [g 8 (by decide)]; exact reg.cur
  cases e : (components ys).isEmpty with
  | true =>
    rw [e] at br
    exact ⟨_,b5,mem,⟨⟨kept.ptr,kept.bp,buf,kept.leaf,kept.dir,kept.idx⟩,cur,jx⟩,.inl ⟨br,rfl⟩⟩
  | false =>
    rw [e] at br
    have b6 := b5.next i203fe2 br trivial
    have b7 := b6.next i203fe7 rfl trivial
    have b8 := b7.next i203fe9 rfl trivial
    have b9 := b8.next i203feb rfl trivial
    refine ⟨_,b9,mem,⟨⟨kept.ptr,kept.bp,buf,kept.leaf,kept.dir,kept.idx⟩,cur,jx⟩,
      .inr ⟨rfl,rfl,buf,kept.leaf,jx,?_⟩⟩
    change ((t.g 1).setWidth 32 ^^^ (t.g 1).setWidth 32).setWidth 64 = 0
    simp

private def lastByte (ys : Spec.Bytes) : Byte := if (components ys).isEmpty then 1 else 0

private theorem checkLast (pc : s.pc = 0x204038) (d : Data s.ram)
    (reg : Cursor sp p q i b s) (f : Front s.ram b j ys) (P : Word → Prop) :
    ∃ t, Steps P s t ∧ t.pc = 0x20407b ∧ t.ram = s.ram ∧ Cursor sp p q i b t ∧
      (t.g 11).setWidth 8 = lastByte ys := by
  have lt := f.lt
  have le := f.le
  have a := (Steps.refl P s).next i204038 pc trivial
  have z := a.next i20403b rfl trivial
  have e := z.next i204042 rfl rfl
  have h := e.next i204044 (by
    change (if condHolds 7 (cmpSpec ((s.g 13).setWidth 32) 0xff#32) then 0x204066#64 else 0x204044) = _
    rw [within reg.pos (by omega)]; rfl) trivial
  have u := h.next i204047 rfl trivial
  have pos : ((s.g 13).setWidth 32).setWidth 64 = num b := by rw [reg.pos,trimIndex (by omega)]
  obtain ⟨t,v,dest,mem,idx,g⟩ := lookAhead
    (s := i204047.step (i204044.step (i204042.step (i20403b.step (i204038.step s))))) rfl d reg.buf pos f P
  change t.ram = s.ram at mem
  have w := u.trans v
  have buf := (g 12 (by decide)).trans reg.buf
  have b1 := w.next i204066 dest trivial
  have b2 := b1.next i204069 rfl trivial
  have b3 := b2.next i20406e rfl rfl
  have b4 := b3.next i204070 (by
    change (if condHolds 7 (cmpSpec ((t.g 0).setWidth 32) 0xff#32) then 0x20407b#64 else 0x204070) = _
    rw [within idx lt]; rfl) trivial
  have jx : ((t.g 0).setWidth 32).setWidth 64 = num j := by rw [idx,trimIndex lt]
  have b5 := b4.next i204072 rfl (by have rd := pathRead (s := t) (mem.symm ▸ d) buf jx lt; exact ⟨rd.backed,rd.covered⟩)
  have b6 := b5.next i204077 rfl rfl
  have cur : (t.g 8).setWidth 32 = BitVec.ofNat 32 i := by rw [g 8 (by decide)]; exact reg.cur
  refine ⟨_,b6,rfl,mem,⟨⟨(g 4 (by decide)).trans reg.ptr,(g 5 (by decide)).trans reg.bp,buf,
    (g 3 (by decide)).trans reg.leaf,(g 15 (by decide)).trans reg.dir,(g 14 (by decide)).trans reg.idx⟩,
    cur,(g 13 (by decide)).trans reg.pos⟩,?_⟩
  change (mergeGPR 8 (if condHolds 4 (cmpSpec (memLoad t.ram (t.g 12 +
    ((((t.g 0).setWidth 32).setWidth 64) <<< 0) + 0) 8) 0#8) then 1#8 else 0#8)
      (mergeGPR 8 1 (t.g 11))).setWidth 8 = _
  rw [lowByte,chEq (s := t) buf jx,mem,condHolds_4,cmpSpec_ZF,
    f.flag]
  rfl

private theorem execCond (m owner uid : BitVec 32) :
    ((((if !(condHolds 4 (cmpSpec (((owner.setWidth 64).setWidth 32)) uid))
      then ((m.setWidth 64).setWidth 32)
      else (((((((m.setWidth 64).setWidth 32).setWidth 64).setWidth 32) >>> 6).setWidth 64).setWidth 32)
      ).setWidth 64).setWidth 8 &&& 1) == 0) = !execAllowed m owner uid := by
  simp only [lo_of_setWidth64,condHolds_4,cmpSpec_ZF,execAllowed,bne, Bool.not_not]
  rw [BitVec.setWidth_setWidth (by decide)]
  by_cases eq : owner = uid <;> simp [eq]

private theorem field (d : Data m) (l : i < 256) (off : Nat) (h : off ≤ 32) :
    LowArea m (base i + num off) 4 := by
  have := baseNat l
  have := displaced (base i) off (by omega)
  exact Live.area d (by decide) (by decide) (by omega) (by omega)

private theorem directory (pc : s.pc = 0x20407b) (ctx : Context m who sp p q xs s)
    (reg : Cursor sp p q i j s) (l : i < 256) (P : Word → Prop) :
    ∃ t, Steps P s t ∧ t.ram = s.ram ∧ Cursor sp p q i j t ∧ t.g 10 = 1 ∧
      t.g 11 = s.g 11 ∧ t.g 1 = inodeOffset (BitVec.ofNat 32 i) ∧
      ((t.pc = 0x2040d5 ∧ checkDir m who i = 0) ∨
       (t.pc = 0x203f8d ∧ checkDir m who i ≠ 0 ∧ t.g 0 = checkDir m who i)) := by
  let mem := s.ram
  let proc := savedProcess mem (s.g 5)
  let off := inodeOffset ((s.g 8).setWidth 32)
  have loc : processSlot (s.g 5) = sp + num 16 := stackAt reg.bp 16 rfl
  have process : proc = Roles.procAddr who := by unfold proc savedProcess; rw [loc]; exact ctx.proc
  have slot : LowArea mem (processSlot (s.g 5)) 8 := by
    have lo := ctx.w.low
    have hi := ctx.w.high
    have := displaced sp 16 (by omega)
    rw [loc]; exact ctx.w.stack.area (by omega) (by omega) (by omega) (by omega)
  have uidArea : LowArea mem (proc + 0x2bc) 4 := by
    rw [process]; exact procField ctx.w.data who (n := 0x2bc) (by decide)
  have addr : off = inodeOffset (BitVec.ofNat 32 i) := by unfold off; rw [reg.cur]
  have f1 : off + 0x222af0 = base i + 16 := by rw [addr]; exact fieldEq l 16
  have f2 : off + 0x222af4 = base i + 20 := by rw [addr]; exact fieldEq l 20
  have modeArea : LowArea mem (off + 0x222af0) 4 := by rw [f1]; exact field ctx.w.data l 16 (by decide)
  have ownerArea : LowArea mem (off + 0x222af4) 4 := by rw [f2]; exact field ctx.w.data l 20 (by decide)
  let mode := memLoad mem (off + 0x222af0) 32
  let owner := memLoad mem (off + 0x222af4) 32
  let uid := memLoad mem (proc + 0x2bc) 32
  let rv := dirCheck mode owner uid
  have spec : rv = checkDir m who i := by
    unfold rv mode owner uid
    rw [process,f1,f2]; exact ctx.eq.check who l
  rw [← spec]
  have a := Steps.refl P s
  have b := a.next i20407b pc trivial
  have c := b.next i20407e rfl trivial
  have d := c.next i204085 rfl (areaRead modeArea rfl)
  have e := d.next i20408b rfl trivial
  have f := e.next i20408d rfl trivial
  have g := f.next i204093 rfl trivial
  have i := g.next i20409a rfl trivial
  have j := i.next i2040a0 rfl trivial
  have u := j.next i2040a6 rfl rfl
  have flag : condHolds 4 (cmpSpec
      (((((((mode.setWidth 64).setWidth 32).setWidth 64).setWidth 32) &&& 0xf000#32).setWidth 64).setWidth 32)
      0x4000#32) = decide (mode &&& 0xf000#32 = 0x4000#32) := by
    rw [lo_of_setWidth64,lo_of_setWidth64,lo_of_setWidth64,condHolds_4,cmpSpec_ZF,
      Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]
  have branch := congrArg (fun t : Bool => if !t then (0x203f8d : Word) else 0x2040ac) flag
  by_cases dir : mode &&& 0xf000#32 = 0x4000#32
  case neg =>
    have eq : rv = enotdir := ite_eq_right dir
    have no : rv ≠ 0 := by rw [eq]; decide
    exact ⟨_,u,rfl,⟨⟨reg.ptr,reg.bp,reg.buf,reg.leaf,reg.dir,reg.idx⟩,reg.cur,reg.pos⟩,rfl,rfl,addr,
      .inr ⟨branch.trans (by rw [decide_eq_false dir]; rfl),no,eq.symm⟩⟩
  have t := u.next i2040ac (branch.trans (by rw [decide_eq_true dir]; rfl)) (areaRead ownerArea rfl)
  have t1 := t.next i2040b2 rfl trivial
  have t2 := t1.next i2040b4 rfl trivial
  have t3 := t2.next i2040b7 rfl (areaRead slot rfl)
  have t4 := t3.next i2040bb rfl (areaRead uidArea rfl)
  have t5 := t4.next i2040c1 rfl rfl
  have t6 := t5.next i2040c4 rfl trivial
  have t7 := t6.next i2040cb rfl trivial
  have t8 := t7.next i2040cf rfl rfl
  have test := congrArg (fun t : Bool => if t then (0x203f8d : Word) else 0x2040d5)
    (execCond mode owner uid)
  by_cases ok : execAllowed mode owner uid = true
  · have eq : rv = 0 := by unfold rv dirCheck; rw [ite_eq_left dir,ite_eq_left ok]
    exact ⟨_,t8,rfl,⟨⟨reg.ptr,reg.bp,reg.buf,reg.leaf,reg.dir,reg.idx⟩,reg.cur,reg.pos⟩,rfl,rfl,addr,
      .inl ⟨test.trans (by rw [ok]; rfl),eq⟩⟩
  · have eq : rv = eacces := by unfold rv dirCheck; rw [ite_eq_left dir,ite_eq_right ok]
    exact ⟨_,t8,rfl,⟨⟨reg.ptr,reg.bp,reg.buf,reg.leaf,reg.dir,reg.idx⟩,reg.cur,reg.pos⟩,rfl,rfl,addr,
      .inr ⟨test.trans (by simp [ok]),by rw [eq]; decide,eq.symm⟩⟩

private theorem dotBranch (pc : s.pc = 0x2040d5) (d : Data s.ram)
    (reg : Cursor sp p q i b s) (P : Word → Prop) :
    ∃ t, Steps P s t ∧ t.ram = s.ram ∧ Cursor sp p q i b t ∧
      t.g 1 = s.g 1 ∧ t.g 10 = s.g 10 ∧ t.g 11 = s.g 11 ∧
      t.pc = classifyLeaf s.ram (s.g 3) := by
  let m := s.ram
  let leaf := s.g 3
  have read (a : Word) (l : a.toNat ≤ 2) : LowArea m (leaf + a) 1 := by
    have e : leaf.toNat = 0x629400 := by unfold leaf; rw [reg.leaf]; rfl
    have : (leaf+a).toNat = leaf.toNat + a.toNat := by rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]
    exact Live.area d (by decide) (by decide) (by omega) (by omega)
  let x := memLoad m (leaf + 0) 8
  let y := memLoad m (leaf + 1) 8
  let z := memLoad m (leaf + 2) 8
  let target := classifyLeaf m leaf
  have a := Steps.refl P s
  have b := a.next i2040d5 pc (areaRead (read 0 (by decide)) rfl)
  have c := b.next i2040d8 rfl rfl
  have flag : condHolds 4 (cmpSpec x 0x2e#8) = decide (x = 0x2e#8) := by
    rw [condHolds_4,cmpSpec_ZF,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]
  have first := congrArg (fun b : Bool => if !b then (0x2040f5 : Word) else 0x2040da) flag
  by_cases dot : x = 0x2e#8
  case neg =>
    have eq : target = 0x2040f5 := ite_eq_left dot
    exact ⟨_,c,rfl,⟨⟨reg.ptr,reg.bp,reg.buf,reg.leaf,reg.dir,reg.idx⟩,reg.cur,reg.pos⟩,rfl,rfl,rfl,(first.trans (by rw [decide_eq_false dot]; exact eq.symm))⟩
  have d := c.next i2040da (first.trans (by rw [decide_eq_true dot]; rfl))
    (areaRead (read 1 (by decide)) rfl)
  have e := d.next i2040de rfl trivial
  have f := e.next i2040e0 rfl rfl
  have cmp (b : BitVec 8) :
      (((y.setWidth 32).setWidth 64).setWidth 32 == b.setWidth 32) = decide (y = b) := by
    rw [lo_of_setWidth64,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]
    constructor
    · intro eq
      have eq' := congrArg (BitVec.setWidth 8) eq
      rw [BitVec.setWidth_setWidth (by decide),BitVec.setWidth_setWidth (by decide)] at eq'
      simpa using eq'
    · intro eq; rw [eq]
  let a32 := ((y.setWidth 32).setWidth 64).setWidth 32
  have zero : ((a32 &&& a32) == 0) = decide (y = 0#8) := by
    rw [BitVec.and_self]
    exact cmp 0
  have second := congrArg (fun b : Bool => if b then (0x204200 : Word) else 0x2040e6) zero
  by_cases endName : y = 0#8
  · have eq : target = 0x204200 := by
      unfold target classifyLeaf
      rw [ite_eq_right (fun ne => ne dot),ite_eq_left endName]
    exact ⟨_,f,rfl,⟨⟨reg.ptr,reg.bp,reg.buf,reg.leaf,reg.dir,reg.idx⟩,reg.cur,reg.pos⟩,rfl,rfl,rfl,(second.trans (by rw [decide_eq_true endName]; exact eq.symm))⟩
  have g := f.next i2040e6 (second.trans (by rw [decide_eq_false endName]; rfl)) trivial
  have j := g.next i2040e9 rfl rfl
  have cmpDot : condHolds 4 (cmpSpec a32 0x2e#32) = decide (y = 0x2e#8) := by
    rw [condHolds_4,cmpSpec_ZF]
    exact cmp 0x2e
  have third := congrArg (fun b : Bool => if !b then (0x2040f5 : Word) else 0x2040eb) cmpDot
  have eq : target = if y = 0x2e#8 ∧ z = 0#8 then 0x20420c else 0x2040f5 := by
    unfold target classifyLeaf
    rw [ite_eq_right (fun ne => ne dot),ite_eq_right endName]
  by_cases secondDot : y = 0x2e#8
  case neg =>
    have same : target = 0x2040f5 := eq.trans (ite_eq_right (fun bad => secondDot bad.1))
    exact ⟨_,j,rfl,⟨⟨reg.ptr,reg.bp,reg.buf,reg.leaf,reg.dir,reg.idx⟩,reg.cur,reg.pos⟩,rfl,rfl,rfl,(third.trans (by rw [decide_eq_false secondDot]; exact same.symm))⟩
  have p := j.next i2040eb (third.trans (by rw [decide_eq_true secondDot]; rfl))
    (areaRead (read 2 (by decide)) rfl)
  have q := p.next i2040ef rfl rfl
  refine ⟨_,q,rfl,⟨⟨reg.ptr,reg.bp,reg.buf,reg.leaf,reg.dir,reg.idx⟩,reg.cur,reg.pos⟩,rfl,rfl,rfl,?_⟩
  change (if condHolds 4 (cmpSpec z 0#8) then 0x20420c else 0x2040f5) = target
  rw [eq,condHolds_4,cmpSpec_ZF]
  simp [secondDot]

private theorem classEq (name : HoldsName m leafA part) (term : Terminated m leafA part.length)
    (ne : part ≠ []) :
    classifyLeaf m leafA =
      if part = [0x2e] then 0x204200 else if part = [0x2e,0x2e] then 0x20420c else 0x2040f5 := by
  obtain ⟨a,tail,rfl⟩ := List.exists_cons_of_ne_nil ne
  have fst : memLoad m (leafA + 0) 8 = a := name 0 (by simp)
  unfold classifyLeaf
  rw [fst]
  by_cases first : a = 0x2e#8
  case neg =>
    rw [ite_eq_left first]; simp [first]
  rw [first] at name term ⊢
  rw [ite_eq_right (fun n => n rfl)]
  cases tail with
  | nil =>
    have zero : memLoad m (leafA + 1) 8 = 0#8 := term.nul
    rw [ite_eq_left zero]; rfl
  | cons b tail =>
    have snd : memLoad m (leafA + 1) 8 = b := name 1 (by simp)
    have nz : memLoad m (leafA + 1) 8 ≠ 0#8 := term.nz 1 (by simp)
    rw [ite_eq_right nz,ite_eq_right (show (0x2e#8 :: b :: tail) ≠ [0x2e] by simp),snd]
    cases tail with
    | nil =>
      have zero : memLoad m (leafA + 2) 8 = 0#8 := term.nul
      rw [zero]; simp
    | cons c rest =>
      have nz3 : memLoad m (leafA + 2) 8 ≠ 0#8 := term.nz 2 (by simp)
      rw [ite_eq_right (fun e => nz3 e.2),ite_eq_right (show (0x2e#8 :: b :: c :: rest) ≠ [0x2e,0x2e] by simp)]

private theorem parentAt (h : SameTables m m') (l : i < 256)
    (e : x = inodeOffset (BitVec.ofNat 32 i)) :
    memLoad m' (x + 0x222af8) 32 = BitVec.ofNat 32 (up m i) := by
  have addr : x + 0x222af8 = base i + 24 := by rw [e]; exact fieldEq l 24
  rw [addr]
  exact (h.node l 24 32 (by decide)).trans (by simp [up,parent]; rfl)

private theorem leafFrame (ctx : Context m who sp p q xs s)
    (z : Steps (LookupWrites sp) s t) (name : HoldsName s.ram leafA part) (l : part.length ≤ 60) :
    HoldsName t.ram leafA part := by
  have low := ctx.w.low
  intro k hk
  have := locLeaf (i := k) (by omega)
  refine ((effect ctx.real z).load (leafA + num k) 8 (by omega) ?_).trans (name k hk)
  intro x _ hi
  unfold LookupWrites ScanWrites
  omega

private def resumeAt (ys : Spec.Bytes) : Word :=
  if lastByte ys = 0 then 0x2041a8 else 0x2041da

private structure Pick (sp p q : Word) (i b : Nat) (ys : Spec.Bytes) (v : Option Nat)
    (tag : Byte) (t : View) : Prop extends Cursor sp p q i b t where
  pc : t.pc = resumeAt ys
  idxVal : (t.g 1).setWidth 32 = target32 v
  flag : t.g 10 = 1
  bit : (t.g 2).setWidth 8 = tag

private theorem pickName (pc : s.pc = 0x2040f5) (ctx : Context m who sp p q xs s)
    (reg : Cursor sp p q i b s) (name : HoldsName s.ram leafA part)
    (term : Terminated s.ram leafA part.length)
    (flag : s.g 10 = 1) (last : (s.g 11).setWidth 8 = lastByte ys) :
    ∃ t, Steps (during sp) s t ∧
      Pick sp p q i b ys (childSlot m (BitVec.ofNat 32 i) part) 1 t ∧ HoldsName t.ram leafA part := by
  let c := capture s part.length
  have w : Workspace s.ram (s.g 4) := reg.ptr.symm ▸ ctx.w
  have saved : memLoad s.ram (s.g 4 + num 8) 64 = s.g 3 := by
    rw [reg.ptr,reg.leaf]; exact ctx.leaf
  obtain ⟨u,z,pc',a⟩ := prepareScan flag pc w (by rw [reg.ptr]; exact reg.bp)
    (by rw [reg.leaf]; unfold NameArea; decide) (n := part.length) (by rw [reg.leaf]; exact term) saved
  obtain ⟨t,v,f,exit,h,first⟩ := scanLoop pc' a (by decide)
  have run : Steps (LookupWrites sp) s t := by
    rw [← reg.ptr]
    exact z.trans (f.weaken (fun _ hit => .inl hit))
  have found := lookup_agrees (c := c) (xs := part) (by
    change HoldsName s.ram (s.g 3) part
    rw [reg.leaf]; exact name) rfl first
  change v = slotWord (childSlot s.ram ((s.g 8).setWidth 32) part) at found
  rw [reg.cur,ctx.eq.child _ term.fit] at found
  have index : (t.g 1).setWidth 32 = target32 (childSlot m (BitVec.ofNat 32 i) part) := by
    rw [h.index,found]
    cases e : childSlot m (BitVec.ofNat 32 i) part with
    | none => rfl
    | some j => exact narrowIndex (child_bounded _ _ _ _ e)
  refine ⟨_,run.weaken (fun _ h => .inr h),⟨⟨⟨h.sp.trans reg.ptr,h.bp.trans ?_,h.buf.trans reg.buf,
    h.leaf.trans reg.leaf,h.destDir.trans ?_,h.destIno.trans ?_⟩,h.dir.trans reg.cur,
    h.pos.trans reg.pos⟩,h.pc.trans ?_,index,exit,h.tagged⟩,leafFrame ctx run name term.fit⟩
  · exact congrArg (· + 96) reg.ptr
  · change memLoad s.ram (s.g 4 + num 40) 64 = p
    rw [reg.ptr]; exact ctx.dir
  · change memLoad s.ram (s.g 4 + num 32) 64 = q
    rw [reg.ptr]; exact ctx.idx
  · change (if (s.g 11).setWidth 8 = 0 then 0x2041a8#64 else 0x2041da) = _
    rw [last]; rfl

private theorem pickDot (pc : s.pc = 0x204200)
    (reg : Cursor sp p q i b s) (flag : s.g 10 = 1)
    (last : (s.g 11).setWidth 8 = lastByte ys) :
    ∃ t, Steps (during sp) s t ∧ Pick sp p q i b ys (some i) 0 t := by
  have a := (Steps.refl (during sp) s).next i204200 pc trivial
  have c := a.next i204202 rfl trivial
  have d := c.next i204205 rfl trivial
  have e := d.next i204208 rfl rfl
  have tag : ((((s.g 2).setWidth 32 ^^^ (s.g 2).setWidth 32).setWidth 64).setWidth 8) = 0 := by simp
  have idx : (((s.g 8).setWidth 32).setWidth 64).setWidth 32 = BitVec.ofNat 32 i := by
    rw [lo_of_setWidth64,reg.cur]
  have br : (if ((s.g 11).setWidth 8 &&& (s.g 11).setWidth 8) == 0 then 0x2041a8#64 else 0x20420a) =
      if lastByte ys = 0 then 0x2041a8 else 0x20420a := by rw [last]; simp
  by_cases l : lastByte ys = 0
  · rw [ite_eq_left l] at br
    exact ⟨_,e,⟨⟨reg.ptr,reg.bp,reg.buf,reg.leaf,reg.dir,reg.idx⟩,reg.cur,reg.pos⟩,
      br.trans (ite_eq_left l).symm,idx,flag,tag⟩
  have f := e.next i20420a (br.trans (ite_eq_right l)) trivial
  exact ⟨_,f,⟨⟨reg.ptr,reg.bp,reg.buf,reg.leaf,reg.dir,reg.idx⟩,reg.cur,reg.pos⟩,
    (ite_eq_right l).symm,idx,flag,tag⟩

private theorem pickParent (pc : s.pc = 0x20420c) (ctx : Context m who sp p q xs s)
    (reg : Cursor sp p q i b s) (l : i < 256) (flag : s.g 10 = 1)
    (off : s.g 1 = inodeOffset (BitVec.ofNat 32 i)) (last : (s.g 11).setWidth 8 = lastByte ys) :
    ∃ t, Steps (during sp) s t ∧ Pick sp p q i b ys (some (up m i)) 0 t := by
  have addr : s.g 1 + 0x222af8 = base i + 24 := by rw [off]; exact fieldEq l 24
  have a := (Steps.refl (during sp) s).next i20420c pc (by
    change Readable _ (s.g 1 + 0x222af8) 4
    rw [addr]; exact areaRead (field ctx.w.data l 24 (by decide)) rfl)
  have c := a.next i204212 rfl trivial
  have d := c.next i204214 rfl trivial
  have e := d.next i204217 rfl rfl
  have tag : ((((s.g 2).setWidth 32 ^^^ (s.g 2).setWidth 32).setWidth 64).setWidth 8) = 0 := by simp
  have idx : ((memLoad s.ram (s.g 1 + 0x222af8) 32).setWidth 64).setWidth 32 =
      BitVec.ofNat 32 (up m i) := by rw [lo_of_setWidth64,parentAt ctx.eq l off]
  have br : (if !(((s.g 11).setWidth 8 &&& (s.g 11).setWidth 8) == 0) then 0x2041da#64 else 0x204219) =
      if lastByte ys = 0 then 0x204219 else 0x2041da := by rw [last]; simp
  by_cases z : lastByte ys = 0
  · have f := e.next i204219 (br.trans (ite_eq_left z)) trivial
    exact ⟨_,f,⟨⟨reg.ptr,reg.bp,reg.buf,reg.leaf,reg.dir,reg.idx⟩,reg.cur,reg.pos⟩,
      (ite_eq_left z).symm,idx,flag,tag⟩
  exact ⟨_,e,⟨⟨reg.ptr,reg.bp,reg.buf,reg.leaf,reg.dir,reg.idx⟩,reg.cur,reg.pos⟩,
    (br.trans (ite_eq_right z)).trans (ite_eq_right z).symm,idx,flag,tag⟩

def status : Resolution → Word
  | .ok .. => 0
  | .error e => e

def Published (m : Ram) (p q : Word) : Resolution → Prop
  | .error _ => True
  | .ok dir tgt leaf => memLoad m p 32 = BitVec.ofNat 32 dir ∧
      memLoad m q 32 = target32 tgt ∧ HoldsName m leafA leaf

private def Ends (sp p q : Word) (s : View) (ans : Resolution) :=
  ∃ t, Steps (actions sp p q) s t ∧ t.pc = 0x20423f ∧ t.g 4 = sp ∧
    t.g 0 = status ans ∧ Published t.ram p q ans

variable {ans : Resolution} {v : Option Nat}

private theorem Ends.before (z : Steps (during sp) s t) (h : Ends sp p q t ans) :
    Ends sp p q s ans := by
  obtain ⟨u,y,d⟩ := h
  exact ⟨_,(z.weaken (widen sp p q)).trans y,d⟩

private theorem exitFlag (pc : s.pc = 0x203f8d) (f : s.g 10 = 1) (P : Word → Prop) :
    ∃ t, Steps P s t ∧ t.pc = 0x20423f ∧ t.g 4 = s.g 4 ∧ t.g 0 = s.g 0 ∧ t.ram = s.ram := by
  have a := (Steps.refl P s).next i203f8d pc trivial
  have b := a.next i203f90 rfl trivial
  have c := b.next i203f93 rfl rfl
  refine ⟨_,c,?_,rfl,rfl,rfl⟩
  change (if !(((s.g 10).setWidth 32 &&& (s.g 10).setWidth 32) == 0) then 0x20423f#64 else 0x203f99) = _
  rw [f]; rfl

private theorem fail (pc : s.pc = 0x203f8d) (f : s.g 10 = 1) (ptr : s.g 4 = sp) :
    Ends sp p q s (.error (s.g 0)) := by
  obtain ⟨t,z,h,g,a,_⟩ := exitFlag pc f (actions sp p q)
  exact ⟨_,z,h,g.trans ptr,a,trivial⟩

private theorem longPart {s : View} {j : Nat} (pc : s.pc = 0x203ff0) (d : Data s.ram)
    (ptr : s.g 4 = sp) (reg : PartRegs s b j) (piece : Piece s.ram b part)
    (l : j ≤ 60) (long : 60 < part.length) : Ends sp p q s (.error einval) := by
  have := piece.fits
  obtain ⟨t,z,mem,g,ch,ans⟩ := partRead pc d reg (by omega)
  rw [piece.data j (by omega)] at ans ch
  have h : t.pc = 0x203ffe := by
    rcases ans with ⟨_,e⟩|⟨h,_⟩
    · exact False.elim (e.elim (piece.nonzero _ (by omega)) (piece.ordinary _ (by omega)))
    exact h
  have regs : PartRegs t b j :=
    ⟨(g 12 (by decide)).trans reg.buf,(g 3 (by decide)).trans reg.leaf,
      (g 13 (by decide)).trans reg.index,(g 1 (by decide)).trans reg.count⟩
  have rsp := (g 4 (by decide)).trans ptr
  by_cases endAt : j = 60
  · subst j
    have a := z.next i203ffe h trivial
    have n := a.next i204002 rfl rfl
    have y := n.next i203f80 (nextByEq regs.count) trivial
    have f := y.next i203f87 rfl trivial
    exact Ends.before (f.weaken (fun _ h => .inl h)) (fail rfl rfl rsp)
  obtain ⟨u,y,pc',eq,next,st⟩ := partAdvance h (mem.symm ▸ d) regs (by omega) (by omega)
  rw [mem,ch] at eq
  have d' : Data u.ram := by rw [eq]; exact d.store
  have p' : Piece u.ram b part := by rw [eq]; exact piece.store (by omega) _
  exact Ends.before ((z.trans y).weaken (fun _ h => .inl h))
    (longPart pc' d' (st.1.trans rsp) next p' (by omega) long)
termination_by 60-j

private theorem areaStore {value : BitVec n} (a : LowArea m x i) :
    LowArea (memStore m y value) x i :=
  ⟨⟨a.1.lo,a.1.hi,fun j l => memStore_isSome _ _ _ _ (a.1.live j l)⟩,a.2⟩

private theorem writeArea (a : LowArea m x i) (e : s.ram = m)
    (cover : ∀ z, RangeMask x i z → P z) : WritableBytes s x i (locked P) := by
  apply areaWrite a e
  intro j hj
  apply cover
  unfold RangeMask
  rw [a.1.addr hj]; omega

private theorem writeLeaf (d : Data s.ram) (sp p q : Word) :
    WritableBytes s leafA 1 (locked (actions sp p q)) := by
  apply writeArea (Live.area d (by decide) (by decide) (by decide) (by decide)) rfl
  exact fun _ hit => .inl (.inl ⟨hit.1,Nat.lt_of_lt_of_le hit.2 (by decide)⟩)

private def pairMem (m : Ram) (p q : Word) (i : Nat) (v : Option Nat) :=
  memStore (memStore m p (BitVec.ofNat 32 i)) q (target32 v)

private theorem pairFacts (h : Outputs m sp p q) (low : 0x1200000 + 16 ≤ sp.toNat)
    (leaf : HoldsName m leafA part) (short : part.length ≤ 60) :
    Published (pairMem m p q i v) p q (.ok i v part) := by
  have hp := h.dir.2
  have hq := h.idx.2
  have pl := h.dirLo
  have ql := h.idxLo
  refine ⟨?_,memLoad_memStore _ _ (by decide) (by decide) _,?_⟩
  · unfold pairMem
    rw [apart _ hq hp h.apart.symm]
    exact memLoad_memStore _ _ (by decide) (by decide) _
  · intro j hj
    have := locLeaf (i := j) (by omega)
    unfold pairMem atByte
    rw [apart _ hq (by omega) (by omega),apart _ hp (by omega) (by omega)]
    exact leaf j hj

private theorem storePair (pc : s.pc = 0x2041f3) (reg : Kept sp p q s) (flag : s.g 10 = 1)
    (out : Outputs s.ram sp p q) (low : 0x1200000 + 16 ≤ sp.toNat)
    (dir : (s.g 0).setWidth 32 = BitVec.ofNat 32 i) (idx : (s.g 1).setWidth 32 = target32 v)
    (leaf : HoldsName s.ram leafA part) (short : part.length ≤ 60) :
    Ends sp p q s (.ok i v part) := by
  have z := Steps.refl (actions sp p q) s
  have a := z.next i2041f3 pc (by
    change WritableBytes s (s.g 15 + 0) 4 _
    rw [reg.dir,addZero]
    exact writeArea out.dir rfl (fun _ hit => .inr (.inl hit)))
  have b := a.next i2041f6 rfl (by
    change WritableBytes _ (s.g 14 + 0) 4 _
    rw [reg.idx,addZero]
    exact writeArea (areaStore out.idx) rfl (fun _ hit => .inr (.inr hit)))
  have c := b.next i2041f9 rfl trivial
  have e := c.next i2041fb rfl trivial
  let u := i2041fb.step (i2041f9.step (i2041f6.step (i2041f3.step s)))
  obtain ⟨t,f,h,ptr,ax,mem⟩ := exitFlag (s := u) rfl flag (actions sp p q)
  refine ⟨_,e.trans f,h,ptr.trans reg.ptr,ax.trans ?_,?_⟩
  · change ((s.g 0).setWidth 32 ^^^ (s.g 0).setWidth 32).setWidth 64 = 0
    simp
  rw [mem]
  change Published (memStore (memStore s.ram (s.g 15 + 0) ((s.g 0).setWidth 32))
    (s.g 14 + 0) ((s.g 1).setWidth 32)) _ _ _
  rw [reg.dir,reg.idx,addZero,addZero,dir,idx]
  exact pairFacts out low leaf short

private theorem slashOnly (pc : s.pc = 0x20421b) (ctx : Context m who sp p q xs s)
    (reg : Cursor sp p q i b s) (l : i < 256) : Ends sp p q s (Spec.self m i) := by
  have off : inodeOffset ((s.g 8).setWidth 32) = inodeOffset (BitVec.ofNat 32 i) := by rw [reg.cur]
  have addr : inodeOffset ((s.g 8).setWidth 32) + 0x222af8 = base i + 24 := by
    rw [off]; exact fieldEq l 24
  have z := Steps.refl (actions sp p q) s
  have a := z.next i20421b pc trivial
  have b1 := a.next i20421e rfl trivial
  have b2 := b1.next i204225 rfl (by
    change Readable _ (inodeOffset ((s.g 8).setWidth 32) + 0x222af8) 4
    rw [addr]; exact areaRead (field ctx.w.data l 24 (by decide)) rfl)
  have b3 := b2.next i20422b rfl (by
    change WritableBytes _ (s.g 15 + 0) 4 _
    rw [reg.dir,addZero]
    exact writeArea ctx.out.dir rfl (fun _ hit => .inr (.inl hit)))
  have b4 := b3.next i20422e rfl (by
    change WritableBytes _ (s.g 14 + 0) 4 _
    rw [reg.idx,addZero]
    exact writeArea (areaStore ctx.out.idx) rfl (fun _ hit => .inr (.inr hit)))
  have b5 := b4.next i204231 rfl (by
    change WritableBytes _ (s.g 3 + 0) 1 _
    rw [reg.leaf,addZero]
    refine writeLeaf ?_ sp p q
    exact ctx.w.data.store.store)
  have b6 := b5.next i204234 rfl trivial
  have b7 := b6.next i204236 rfl trivial
  let u := (memLoad s.ram (inodeOffset ((s.g 8).setWidth 32) + 0x222af8) 32).setWidth 64
  refine ⟨_,b7,rfl,reg.ptr,?_,?_⟩
  · change (u.setWidth 32 ^^^ u.setWidth 32).setWidth 64 = 0
    simp
  change Published (memStore (memStore (memStore s.ram (s.g 15 + 0) (u.setWidth 32))
    (s.g 14 + 0) ((s.g 8).setWidth 32)) (s.g 3 + 0) (0#8)) p q _
  have ueq : u.setWidth 32 = BitVec.ofNat 32 (up m i) := by
    unfold u; rw [lo_of_setWidth64,parentAt ctx.eq l off]
  rw [ueq,reg.dir,reg.idx,reg.leaf,addZero,addZero,addZero,reg.cur]
  have hp := ctx.out.dir.2
  have hq := ctx.out.idx.2
  have pl := ctx.out.dirLo
  have ql := ctx.out.idxLo
  have low := ctx.w.low
  have al : leafA.toNat = 0x629400 := rfl
  refine ⟨?_,?_,?_⟩
  · rw [apart _ (by omega) hp (by omega),apart _ hq hp ctx.out.apart.symm]
    exact memLoad_memStore _ _ (by decide) (by decide) _
  · rw [apart _ (by omega) hq (by omega)]
    exact memLoad_memStore _ _ (by decide) (by decide) _
  · intro j hj
    have eq : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    unfold atByte
    rw [show num 0 = 0 by rfl,addZero]
    exact memLoad_memStore_8 _ _ _

private theorem finishDot (pc : s.pc = 0x2041da) (ctx : Context m who sp p q xs s)
    (reg : Kept sp p q s) (l : i < 256) (idx : (s.g 1).setWidth 32 = BitVec.ofNat 32 i)
    (flag : s.g 10 = 1) (tag : (s.g 2).setWidth 8 = 0) : Ends sp p q s (Spec.self m i) := by
  have z := Steps.refl (during sp) s
  have a := z.next i2041da pc trivial
  have c := a.next i2041dd rfl trivial
  have d := c.next i2041df rfl rfl
  have f := d.next i2041e1 (by
    change (if !(((s.g 2).setWidth 8 &&& (s.g 2).setWidth 8) == 0) then 0x2041f3#64 else 0x2041e1) = _
    rw [tag]; rfl) (by
    change WritableBytes _ (s.g 3 + 0) 1 _
    rw [reg.leaf,addZero]
    refine writeArea (Live.area ctx.w.data (by decide) (by decide) (by decide) (by decide)) ?_ ?_
    · rfl
    exact fun _ hit => .inl ⟨hit.1,Nat.lt_of_lt_of_le hit.2 (by decide)⟩)
  have g := f.next i2041e4 rfl trivial
  have h := g.next i2041e6 rfl trivial
  have addr : inodeOffset ((s.g 1).setWidth 32) + 0x222af8 = base i + 24 := by
    rw [idx]; exact fieldEq l 24
  have y := h.next i2041ed rfl (by
    change Readable _ (inodeOffset ((s.g 1).setWidth 32) + 0x222af8) 4
    rw [addr]
    exact areaRead (areaStore (field ctx.w.data l 24 (by decide))) rfl)
  have moved := ctx.move y
  apply Ends.before y
  unfold Spec.self
  refine storePair rfl ⟨reg.ptr,reg.bp,reg.buf,reg.leaf,reg.dir,reg.idx⟩ flag moved.out
    ctx.w.low ?_ idx ?_ (by decide)
  · change ((memLoad (memStore s.ram (s.g 3 + 0) (0#8))
      (inodeOffset ((s.g 1).setWidth 32) + 0x222af8) 32).setWidth 64).setWidth 32 = _
    rw [lo_of_setWidth64]
    exact parentAt moved.eq l (congrArg inodeOffset idx)
  · intro j hj
    have eq : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    change memLoad (memStore s.ram (s.g 3 + 0) (0#8)) (leafA + 0) 8 = 0
    rw [reg.leaf]; exact memLoad_memStore_8 _ _ _

private theorem finishName (pc : s.pc = 0x2041da) (ctx : Context m who sp p q xs s)
    (reg : Cursor sp p q i b s) (idx : (s.g 1).setWidth 32 = target32 v)
    (flag : s.g 10 = 1) (tag : (s.g 2).setWidth 8 = 1)
    (leaf : HoldsName s.ram leafA part) (short : part.length ≤ 60) :
    Ends sp p q s (.ok i v part) := by
  have a := (Steps.refl (during sp) s).next i2041da pc trivial
  have c := a.next i2041dd rfl trivial
  have d := c.next i2041df rfl rfl
  apply Ends.before d
  refine storePair ?_ ⟨reg.ptr,reg.bp,reg.buf,reg.leaf,reg.dir,reg.idx⟩ flag ctx.out
    ctx.w.low ?_ idx leaf short
  · change (if !(((s.g 2).setWidth 8 &&& (s.g 2).setWidth 8) == 0) then 0x2041f3#64 else 0x2041e1) = _
    rw [tag]; rfl
  · exact (lo_of_setWidth64 _).trans reg.cur

private theorem nextPart {tag : Byte} (h : Pick sp p q i b ys v tag s)
    (pc : s.pc = 0x2041a8) (bound : ∀ j, v = some j → j < 256)
    (more : ∀ t j, v = some j → Steps (during sp) s t → t.pc = 0x203f99 →
      Cursor sp p q j b t → Ends sp p q t ans) (no : v = none → ans = .error enoent) :
    Ends sp p q s ans := by
  have a := (Steps.refl (during sp) s).next i2041a8 pc trivial
  have b1 := a.next i2041ab rfl trivial
  have b2 := b1.next i2041ae rfl rfl
  have b3 := b2.next i2041b2 rfl rfl
  have b4 := b3.next i2041b6 rfl trivial
  have b5 := b4.next i2041bd rfl rfl
  have b6 := b5.next i2041c1 rfl trivial
  have z := b6.next i2041c4 rfl trivial
  let miss := condHolds 4 (cmpSpec ((s.g 1).setWidth 32) 0xffffffff#32)
  let x := mergeGPR 8 (if miss then 1#8 else 0#8)
    (((s.g 10).setWidth 32 ^^^ (s.g 10).setWidth 32).setWidth 64)
  cases v with
  | none =>
    have eq : miss = true := by unfold miss; rw [h.idxVal]; rfl
    have flag : x = 1 := by
      unfold x; rw [eq, h.flag]; rfl
    rw [no rfl]
    apply Ends.before z
    have f := exitFlag (s := i2041c4.step (i2041c1.step (i2041bd.step (i2041b6.step
      (i2041b2.step (i2041ae.step (i2041ab.step (i2041a8.step s)))))))) rfl flag (actions sp p q)
    obtain ⟨t,y,dest,ptr,ax,_⟩ := f
    refine ⟨_,y,dest,ptr.trans h.ptr,ax.trans ?_,trivial⟩
    change (if miss then 0xfffffffffffffffe#64 else s.g 9) = enoent
    rw [eq]; rfl
  | some j =>
    have eq : miss = false := by
      unfold miss
      rw [condHolds_4,cmpSpec_ZF,h.idxVal]
      exact beq_eq_false_iff_ne.mpr (active32 (bound j rfl))
    have flag : x = 0 := by unfold x; rw [eq,h.flag]; rfl
    have g := z.next i203f8d rfl trivial
    have y := g.next i203f90 rfl trivial
    have f := y.next i203f93 rfl rfl
    apply Ends.before f
    refine more _ j rfl f ?_ ⟨⟨h.ptr,h.bp,h.buf,h.leaf,h.dir,h.idx⟩,?_,h.pos⟩
    · change (if !((x.setWidth 32 &&& x.setWidth 32) == 0) then 0x20423f#64 else 0x203f99) = _
      rw [flag]; rfl
    · change ((if !miss then (s.g 1).setWidth 32 else (s.g 8).setWidth 32).setWidth 64).setWidth 32 = _
      rw [eq,lo_of_setWidth64]
      exact h.idxVal

private theorem selectPart (pc : s.pc = 0x2040d5) (ctx : Context m who sp p q xs s)
    (reg : Cursor sp p q i b s) (tree : Tree m) (l : i < 256) (flag : s.g 10 = 1)
    (off : s.g 1 = inodeOffset (BitVec.ofNat 32 i)) (last : (s.g 11).setWidth 8 = lastByte post)
    (name : HoldsName s.ram leafA part) (term : Terminated s.ram leafA part.length)
    (ne : part ≠ []) :
    ∃ t tag, Steps (during sp) s t ∧ Pick sp p q i b post (Spec.choose m i part) tag t ∧
      (t.pc = 0x2041da → Ends sp p q t (finishLeaf m i part)) := by
  obtain ⟨u,z,mem,g,ax,fl,ls,dest⟩ := dotBranch pc ctx.w.data reg (during sp)
  rw [reg.leaf,classEq name term ne] at dest
  have ctx' := ctx.move z
  unfold Spec.choose finishLeaf
  by_cases dot : part = [0x2e]
  · rw [ite_eq_left dot] at dest
    rw [ite_eq_left dot,ite_eq_left dot]
    obtain ⟨t,y,h⟩ := pickDot dest g (fl.trans flag) (by rw [ls,last] : (u.g 11).setWidth 8 = lastByte post)
    exact ⟨_,_,z.trans y,h,fun d => finishDot d (ctx'.move y) h.toKept l h.idxVal h.flag h.bit⟩
  rw [ite_eq_right dot] at dest
  rw [ite_eq_right dot,ite_eq_right dot]
  by_cases up : part = [0x2e,0x2e]
  · rw [ite_eq_left up] at dest
    rw [ite_eq_left up,ite_eq_left up]
    obtain ⟨t,y,h⟩ := pickParent dest ctx' g l (fl.trans flag) (ax.trans off)
      (by rw [ls,last] : (u.g 11).setWidth 8 = lastByte post)
    exact ⟨_,_,z.trans y,h,fun d => finishDot d (ctx'.move y) h.toKept (tree.bound i l) h.idxVal h.flag h.bit⟩
  rw [ite_eq_right up] at dest
  rw [ite_eq_right up,ite_eq_right up]
  obtain ⟨t,y,h,leaf⟩ := pickName (part := part) dest ctx' g (by rw [mem]; exact name)
    (by rw [mem]; exact term) (fl.trans flag) (by rw [ls,last] : (u.g 11).setWidth 8 = lastByte post)
  exact ⟨_,_,z.trans y,h,fun d => finishName d (ctx'.move y) h.toCursor h.idxVal h.flag h.bit leaf term.fit⟩

private theorem pieceAt (ctx : Context m who sp p q xs s) (e : xs = pre ++ part ++ post)
    (miss : 0x2f ∉ part) (stop : post = [] ∨ ∃ zs, post = 0x2f :: zs) :
    Piece s.ram pre.length part := by
  subst xs
  refine piece_of_path ctx.bytes ctx.fit ctx.nz ?_ stop
  intro j hj eq
  apply miss
  rw [keyByte,List.getElem?_eq_getElem hj,Option.getD_some] at eq
  exact eq ▸ List.getElem_mem hj

private theorem onePart (pc : s.pc = 0x203ff0) (ctx : Context m who sp p q xs s)
    (reg : Cursor sp p q i pre.length s) (start : PartRegs s pre.length 0)
    (tree : Tree m) (l : i < 256)
    (split : xs = pre ++ part ++ post) (ne : part ≠ []) (miss : 0x2f ∉ part)
    (stop : post = [] ∨ ∃ zs, post = 0x2f :: zs)
    (more : (components post).isEmpty = false → ∀ (t : View) (j : Nat), t.pc = 0x203f99 →
      Context m who sp p q xs t → Cursor sp p q j (pre ++ part).length t → j < 256 →
      Ends sp p q t (Spec.walk m who j (components post))) :
    Ends sp p q s (Spec.walk m who i (part :: components post)) := by
  have piece := pieceAt ctx split miss stop
  rw [Spec.walk]
  by_cases long : 60 < part.length
  · rw [ite_eq_left long]
    exact longPart pc ctx.w.data reg.ptr start piece (by decide) long
  rw [ite_eq_right long]
  obtain ⟨t,run,dest,regs,saved,leaf,term⟩ := extract_component pc ctx.w.data start piece (by omega)
  have z := run.weaken (Q := during sp) (fun _ h => .inl h)
  have ct := ctx.move z
  have g : Cursor sp p q i (pre ++ part).length t := by
    obtain ⟨r4,r5,r8,r14,r15⟩ := saved
    refine ⟨⟨r4.trans reg.ptr,r5.trans reg.bp,regs.buf,regs.leaf,r15.trans reg.dir,r14.trans reg.idx⟩,?_,?_⟩
    · rw [r8,reg.cur]
    · rw [List.length_append]; exact regs.index
  obtain ⟨mid,tail,_,_,f,_⟩ := front ct split
  obtain ⟨u,y,head,mem,here,last⟩ := checkLast dest ct.w.data g f (during sp)
  have cu := ct.move y
  obtain ⟨a,x,mem',keep,flag,ls,off,branch⟩ := directory head cu here l (during sp)
  have ca := cu.move x
  apply Ends.before ((z.trans y).trans x)
  rcases branch with ⟨ok,eq⟩|⟨bad,err,rv⟩
  case inr =>
    rw [ite_eq_left err,←rv]
    exact fail bad flag keep.ptr
  rw [ite_eq_right (fun notZero => notZero eq)]
  obtain ⟨v,tag,w,h,done⟩ := selectPart (part := part) (post := post) ok ca keep tree l flag off
    (by rw [ls,last]) (by rw [mem',mem]; exact leaf) (by rw [mem',mem]; exact term) ne
  apply Ends.before w
  have dest' := h.pc
  unfold resumeAt lastByte at dest'
  cases e : (components post).isEmpty with
  | true =>
    rw [e] at dest'
    exact done dest'
  | false =>
    rw [e] at dest'
    refine nextPart h dest' (fun _ eq => choose_bounded tree l part eq) ?_ ?_
    · intro t j hit steps enter regs'
      simp only [hit]
      exact more e t j enter ((ca.move w).move steps) regs' (choose_bounded tree l part hit)
    · intro no
      rw [no]; rfl

private theorem walkSteps {s : View} {i : Nat} {pre ys : Spec.Bytes}
    (pc : s.pc = 0x203f99) (ctx : Context m who sp p q xs s)
    (reg : Cursor sp p q i pre.length s) (tree : Tree m) (l : i < 256)
    (split : xs = pre ++ ys) : Ends sp p q s (Spec.walk m who i (components ys)) := by
  obtain ⟨mid,tail,h,eq,f,shape⟩ := front ctx split
  obtain ⟨t,z,_,g,branch⟩ := enterPart pc ctx.w.data reg f (during sp)
  apply Ends.before z
  have ct := ctx.move z
  rw [eq] at branch ⊢
  rcases shape with empty|⟨part,post,e,ne,miss,stop⟩
  · subst tail
    rcases branch with ⟨d,_⟩|⟨_,bad,_⟩
    · exact slashOnly d ct g l
    exact False.elim ((by decide : true ≠ false) bad)
  rw [e,compCut ne miss stop] at branch ⊢
  rw [e,← List.append_assoc] at h
  rcases branch with ⟨_,bad⟩|⟨d,_,a⟩
  · exact False.elim ((by decide : false ≠ true) bad)
  apply onePart d ct g a tree l h ne miss stop
  intro _ u j pc' cu regs lt
  exact walkSteps pc' cu regs tree lt h
termination_by (components ys).length
decreasing_by rw [eq,e,compCut ne miss stop,List.length_cons]; omega

private theorem startDir (pc : s.pc = 0x203f57) (w : Workspace s.ram sp) (reg : Kept sp p q s)
    (proc : memLoad s.ram (sp + num 16) 64 = Roles.procAddr who)
    (ax : s.g 0 = ((keyByte xs 0).setWidth 32).setWidth 64)
    (eq : SameTables m s.ram) (P : Word → Prop) :
    ∃ t, Steps P s t ∧ t.pc = 0x203f6a ∧ t.ram = s.ram ∧ Kept sp p q t ∧
      (t.g 8).setWidth 32 = BitVec.ofNat 32 (origin m who xs) := by
  have a := (Steps.refl P s).next i203f57 pc trivial
  have b := a.next i203f5a rfl trivial
  have c := b.next i203f5d rfl rfl
  have br : condHolds 4 (cmpSpec ((s.g 0).setWidth 32) 0x2f#32) = (keyByte xs 0 == 0x2f) := by
    rw [ax,condHolds_4,cmpSpec_ZF]
    exact widenByte _ 0x2f
  by_cases first : keyByte xs 0 = 0x2f
  · refine ⟨_,c,?_,rfl,⟨reg.ptr,reg.bp,reg.buf,reg.leaf,reg.dir,reg.idx⟩,?_⟩
    · change (if condHolds 4 (cmpSpec ((s.g 0).setWidth 32) 0x2f#32) then 0x203f6a#64 else 0x203f5f) = _
      rw [br,first]; rfl
    · change (((s.g 8).setWidth 32 ^^^ (s.g 8).setWidth 32).setWidth 64).setWidth 32 = _
      rw [origin,ite_eq_left first]; simp
  have saved : memLoad s.ram (s.g 5 + 0xffffffffffffffb0) 64 = Roles.procAddr who := by
    rw [stackAt (d := 0xffffffffffffffb0) reg.bp 16 rfl]; exact proc
  have d := c.next i203f5f (by
    change (if condHolds 4 (cmpSpec ((s.g 0).setWidth 32) 0x2f#32) then 0x203f6a#64 else 0x203f5f) = _
    rw [br,beq_eq_false_iff_ne.mpr first]; rfl) (by
    change Readable _ (s.g 5 + 0xffffffffffffffb0) 8
    rw [stackAt (d := 0xffffffffffffffb0) reg.bp 16 rfl]
    refine w.rd (n := 8) (j := 16) ?_ (by decide); rfl)
  have e := d.next i203f63 rfl (by
    change Readable _ (memLoad s.ram (s.g 5 + 0xffffffffffffffb0) 64 + 0x2d4) 4
    rw [saved]; exact areaRead (procField w.data who (n := 0x2d4) (by decide)) rfl)
  refine ⟨_,e,rfl,rfl,⟨reg.ptr,reg.bp,reg.buf,reg.leaf,reg.dir,reg.idx⟩,?_⟩
  change ((memLoad s.ram (memLoad s.ram (s.g 5 + 0xffffffffffffffb0) 64 + 0x2d4) 32).setWidth 64).setWidth 32 = _
  rw [origin,ite_eq_right first,lo_of_setWidth64,saved]
  exact (eq.proc who 0x2d4 (by decide)).trans (by simp [cwd]; rfl)

private theorem spill (w : Workspace s.ram sp) (j : Nat) (l : j+8 ≤ 56) :
    WritableBytes s (sp + num j) 8 (locked (locals sp)) := by
  have lo := w.low
  have hi := w.high
  have := displaced sp j (by omega)
  refine writeArea (w.stack.area (by omega) (by omega) (by omega) (by omega)) rfl ?_
  intro x hit
  unfold RangeMask at hit
  exact .inr ⟨by omega,by omega⟩

private theorem setLocals (pc : s.pc = 0x203f6a) (w : Workspace s.ram sp) (reg : Kept sp p q s)
    (cur : (s.g 8).setWidth 32 = BitVec.ofNat 32 i)
    (proc : memLoad s.ram (sp + num 16) 64 = Roles.procAddr who) :
    ∃ t, Steps (locals sp) s t ∧ t.pc = 0x203f99 ∧ Cursor sp p q i 0 t ∧
      memLoad t.ram (sp + num 8) 64 = leafA ∧ memLoad t.ram (sp + num 16) 64 = Roles.procAddr who ∧
      memLoad t.ram (sp + num 32) 64 = q ∧ memLoad t.ram (sp + num 40) 64 = p := by
  have atLeaf := stackAt (d := 0xffffffffffffffa8) reg.bp 8 rfl
  have atDir := stackAt (d := 0xffffffffffffffc8) reg.bp 40 rfl
  have atIdx := stackAt (d := 0xffffffffffffffc0) reg.bp 32 rfl
  have a := (Steps.refl (locals sp) s).next i203f6a pc (by
    change WritableBytes _ (s.g 3 + 0) 1 _
    rw [reg.leaf,addZero]
    apply writeArea (Live.area w.data (by decide) (by decide) (by decide) (by decide)) rfl
    exact fun _ hit => .inl ⟨hit.1,Nat.lt_of_lt_of_le hit.2 (by decide)⟩)
  have b := a.next i203f6d rfl trivial
  have c := b.next i203f70 rfl (by
    change WritableBytes _ (s.g 5 + 0xffffffffffffffc0) 8 _
    rw [atIdx]; refine spill ?_ 32 (by decide); exact w.store)
  have d := c.next i203f74 rfl (by
    change WritableBytes _ (s.g 5 + 0xffffffffffffffc8) 8 _
    rw [atDir]; refine spill ?_ 40 (by decide); exact w.store.store)
  have e := d.next i203f78 rfl (by
    change WritableBytes _ (s.g 5 + 0xffffffffffffffa8) 8 _
    rw [atLeaf]; refine spill ?_ 8 (by decide); exact w.store.store.store)
  have y := e.next i203f7c rfl trivial
  refine ⟨_,y,rfl,⟨⟨reg.ptr,reg.bp,reg.buf,reg.leaf,reg.dir,reg.idx⟩,cur,?_⟩,?_⟩
  · change ((s.g 13).setWidth 32 ^^^ (s.g 13).setWidth 32).setWidth 64 = num 0
    simp [num]
  let mem := memStore (memStore (memStore (memStore s.ram (s.g 3 + 0) (0#8))
      (s.g 5 + 0xffffffffffffffc0) (s.g 14)) (s.g 5 + 0xffffffffffffffc8) (s.g 15))
      (s.g 5 + 0xffffffffffffffa8) (s.g 3)
  change memLoad mem _ _ = _ ∧ memLoad mem _ _ = _ ∧ memLoad mem _ _ = _ ∧ memLoad mem _ _ = _
  unfold mem
  rw [atLeaf,atDir,atIdx,reg.leaf,reg.dir,reg.idx,addZero]
  have := w.high
  have := w.low
  have := displaced sp 8 (by omega)
  have := displaced sp 16 (by omega)
  have := displaced sp 32 (by omega)
  have := displaced sp 40 (by omega)
  have : leafA.toNat = 0x629400 := rfl
  refine ⟨memLoad_memStore _ _ (by decide) (by decide) _,?_,?_,?_⟩
  · rw [apart _ (by omega) (by omega) (by omega),apart _ (by omega) (by omega) (by omega),
      apart _ (by omega) (by omega) (by omega),apart _ (by omega) (by omega) (by omega),proc]
  · rw [apart _ (by omega) (by omega) (by omega),apart _ (by omega) (by omega) (by omega)]
    exact memLoad_memStore _ _ (by decide) (by decide) _
  · rw [apart _ (by omega) (by omega) (by omega)]
    exact memLoad_memStore _ _ (by decide) (by decide) _

private theorem resolverBody (pc : s.pc = 0x203f57) (w : Workspace s.ram sp) (reg : Kept sp p q s)
    (proc : memLoad s.ram (sp + num 16) 64 = Roles.procAddr who)
    (ax : s.g 0 = ((keyByte xs 0).setWidth 32).setWidth 64)
    (eq : SameTables m s.ram) (out : Outputs s.ram sp p q) (real : Realized s)
    (bytes : HoldsName s.ram pathA xs) (path : UserPath m who src xs) (ne : 0 < xs.length)
    (tree : Tree m) (l : cwd m who < 256) :
    Ends sp p q s (resolvePath m who xs) := by
  obtain ⟨t,z,d,mem,g,cur⟩ := startDir pc w reg proc ax eq (locals sp)
  obtain ⟨u,y,enter,regs,leaf,home,idx,dir⟩ := setLocals d (by rw [mem]; exact w) g cur
    (who := who) (by rw [mem]; exact proc)
  have run := z.trans y
  have f := effect real run
  have lo := w.low
  have hi := w.high
  have fit := path.bound
  have off (x : Word) (low : x.toNat < 0x629400) : ¬locals sp x := by
    have : leafA.toNat = 0x629400 := rfl
    unfold locals leafWrites RangeMask
    omega
  have ctx : Context m who sp p q xs u := by
    refine ⟨f.real,⟨fun x a b => f.live x (by omega) (w.data x a b),lo,hi,
      fun x a b => f.live x (by omega) (w.stack x a b)⟩,out.move f,?_,?_,fit,path.nz,leaf,home,idx,dir⟩
    · intro x hx
      have := hx.2
      exact (f.frame _ (by omega) (off x (by omega))).trans (eq x hx)
    · intro j hj
      have := locPath (i := j) (by omega)
      exact (f.load _ _ (by omega) (fun x _ b => off x (by omega))).trans (bytes _ hj)
  have lim : origin m who xs < 256 := by unfold origin; split <;> omega
  have somePath : xs.isEmpty ≠ true := by
    intro empty
    have nz : xs = [] := List.isEmpty_iff.mp empty
    rw [nz,List.length_nil] at ne
    omega
  rw [resolvePath,ite_eq_right (by omega : ¬ 256 ≤ xs.length),ite_eq_right somePath]
  obtain ⟨v,h,done⟩ := walkSteps (pre := []) (ys := xs) enter ctx regs tree lim rfl
  exact ⟨v,(run.weaken (fun _ hit => .inl hit)).trans h,done⟩

private theorem lowMove (a : LowArea (r.state k).cpu.external x n) (fl : Flow r k l P) :
    LowArea (r.state l).cpu.external x n := by
  refine ⟨⟨a.1.lo,a.1.hi,?_⟩,a.2⟩
  intro j hj
  have := a.2
  exact fl.live _ (.inl (by rw [a.1.addr hj]; omega)) (a.1.live j hj)

private theorem roomMove (a : Workspace (r.state k).cpu.external sp) (fl : Flow r k l P) :
    Workspace (r.state l).cpu.external sp := by
  have := a.high
  exact ⟨a.data.move fl,a.low,a.high,fun x lo hi => fl.live _ (.inl (by omega)) (a.stack x lo hi)⟩

private theorem outMove (a : Outputs (r.state k).cpu.external sp p q) (fl : Flow r k l P) :
    Outputs (r.state l).cpu.external sp p q :=
  ⟨lowMove a.dir fl,lowMove a.idx fl,a.dirLo,a.idxLo,a.apart⟩

private theorem wordFrame {words : List Word} (h : Words m a words)
    (eq : ∀ x : Word, a.toNat ≤ x.toNat → x.toNat < a.toNat + 8 * words.length → m'[x]? = m[x]?) :
    Words m' a words := by
  induction words generalizing a with
  | nil => exact True.intro
  | cons v vs ih =>
    have lo := h.first.lo
    have hi := h.first.hi
    rw [List.length_cons] at eq
    have same (j : Nat) (hj : j < 8) :
        m'[a + BitVec.ofNat 64 j]? = m[a + BitVec.ofNat 64 j]? := by
      have := Pipes.small_add (a := a) (i := j) (by omega)
      exact eq _ (by omega) (by omega)
    refine ⟨⟨⟨lo,hi,?_⟩,(memLoad_eq_of_bytes _ _ _ 64 same).trans h.first.value⟩,ih h.rest ?_⟩
    · intro j hj; rw [same j hj]; exact h.first.live j hj
    · intro x l u
      rw [stepUp h.first.toCell] at l u
      exact eq x (by omega) (by omega)

private theorem pubEq (h : Published m p q ans) (well : WellFormed ans)
    (dp : p.toNat + 4 ≤ 0x1600000) (dq : q.toNat + 4 ≤ 0x1600000)
    (eq : ∀ x : Word, x.toNat < 0x1600000 → m'[x]? = m[x]?) : Published m' p q ans := by
  have same (x : Word) (n : Nat) (l : x.toNat + n/8 ≤ 0x1600000) :
      memLoad m' x n = memLoad m x n :=
    memLoad_eq_of_bytes _ _ _ _ (fun _ _ => eq _ (by rw [Pipes.small_add (by omega)]; omega))
  cases ans with
  | error => exact trivial
  | ok d v leaf =>
    refine ⟨(same p 32 dp).trans h.1,(same q 32 dq).trans h.2.1,?_⟩
    intro j hj
    have := well.2.2
    have := locLeaf (i := j) (by omega)
    exact (same _ 8 (by omega)).trans (h.2.2 _ hj)

def workPtr (top : Word) := top - 48 - 56
def ResolveWrites (top p q x : Word) := StackPart top x ∨ pathBuffers x ∨ OutputSlots p q x

private theorem workNat (top : Word) (low : 0x1200000 ≤ top.toNat) :
    (workPtr top).toNat + 104 = top.toNat := by
  have e : (top-48).toNat = top.toNat - 48 := sub_word_toNat (by change 48 ≤ top.toNat; omega)
  have f : (top-48-56).toNat = (top-48).toNat - 56 := sub_word_toNat (by change 56 ≤ (top-48).toNat; omega)
  unfold workPtr; omega

private theorem workBp (top : Word) : top - 8 = workPtr top + 96 := by
  unfold workPtr
  simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  exact congrArg (top + ·) (by decide)

private theorem localProcess (top : Word) : workPtr top + num 16 = top - 48 - 40 := by
  unfold workPtr
  simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  exact congrArg (top + ·) (by decide)

private theorem resolvedFrame {top : Word} (low : 0x1200000 ≤ top.toNat)
    (w : Workspace m (workPtr top)) (out : Outputs m (workPtr top) p q)
    (fl : Flow r k l (ResolveWrites top p q)) : Preserved r k l .none := by
  have := workNat top low
  have := w.low
  apply preserve (sp := top) (B := fun x => pathBuffers x ∨ OutputSlots p q x)
  apply fl.allow
  rintro x (st|hit)
  · exact .inl st
  refine .inr (.inl ⟨?_,hit⟩)
  have := out.dirLo
  have := out.idxLo
  unfold pathBuffers Scratch OutputSlots RangeMask at hit
  rcases hit with (h|h)|(h|h)
  · exact h.1
  · exact Nat.le_trans (by decide) h.1
  · omega
  · omega

private theorem unwind {entry : Nat} (o : Ordinary r)
    (h : Entering r entry root 0x203f10 ret 23)
    (cop : Copied r entry k root ret who src pathA n)
    (out : Outputs (r.state entry).cpu.external (workPtr (reg (stage r entry) 4)) p q)
    (w : Workspace (r.state entry).cpu.external (workPtr (reg (stage r entry) 4)))
    (well : WellFormed ans) (lim : n ≤ 256)
    (z : Segment r k l root (actions (workPtr (reg (stage r entry) 4)) p q) s)
    (pc : s.pc = 0x20423f) (ptr : s.g 4 = workPtr (reg (stage r entry) 4))
    (ax : s.g 0 = status ans) (result : Published s.ram p q ans) :
    ∃ j, SyscallResult r entry j root ret (reg (stage r entry) 4) (status ans)
        (ResolveWrites (reg (stage r entry) 4) p q) ∧ Published (r.state j).cpu.external p q ans ∧
      Preserved r entry j .none := by
  let top := reg (stage r entry) 4
  let work := workPtr top
  have low : 0x1200000 ≤ top.toNat := h.stack.words.first.lo
  have high : top.toNat + 8 ≤ 0x1600000 := h.stack.words.first.hi
  have nat : work.toNat + 104 = top.toNat := workNat top low
  have pl : work.toNat + 112 ≤ p.toNat := out.dirLo
  have ql : work.toNat + 112 ≤ q.toNat := out.idxLo
  have al : leafA.toNat = 0x629400 := rfl
  have bl : pathA.toNat = 0x629300 := rfl
  have y := z.next o i20423f pc trivial
  have pos : reg (stage r (l+1)) 4 = top - 48 := by
    refine (y.model.regs 4).trans ?_
    change s.g 4 + 56 = _
    rw [ptr,workPtr,BitVec.sub_add_cancel]
  have saved : Words (r.state (l+1)).cpu.external (reg (stage r (l+1)) 4)
      (readStack r entry ret).tail := by
    rw [pos]
    apply wordFrame cop.saved
    intro x lo hi
    change (top - 48).toNat ≤ x.toNat at lo
    change x.toNat < (top - 48).toNat + 8 * 7 at hi
    have eq : (top - 48).toNat = top.toNat - 48 := sub_word_toNat (by change 48 ≤ top.toNat; omega)
    apply y.flow.frame x (.inl (by omega))
    change ¬actions work p q x
    unfold actions locals leafWrites OutputSlots RangeMask
    omega
  have back := restorePath o y.reach pos saved h.low
  have f : Flow r entry (l+1+7) (ResolveWrites top p q) := by
    refine (cop.flow.allow ?_).trans ((y.flow.allow ?_).trans (.plain back.steps))
    · rintro x (st|buf)
      · exact .inl st
      exact .inr (.inl (.inl ⟨buf.1,Nat.lt_of_lt_of_le buf.2 (Nat.add_le_add_left lim _)⟩))
    · intro x hit
      change actions work p q x at hit
      rcases hit with (leaf|st)|fields
      · exact .inr (.inl (.inr leaf))
      · have b : 0x1200000 + 16 ≤ work.toNat := w.low
        exact .inl ⟨by omega,by omega⟩
      exact .inr (.inr fields)
  refine ⟨_,⟨back.dest,back.ptr,back.answer.trans ((y.model.regs 0).trans ax),back.saved,f⟩,
    pubEq result well out.dir.2 out.idx.2 ?_,resolvedFrame low w out f⟩
  exact fun x hx => (back.steps.frame x hx).trans (y.model.mem _ (.inl hx))

theorem resolve_user_direct (o : Ordinary r) (h : Entering r k root 0x203f10 ret 23)
    (map : Direct.Mapped r k root) (proc : reg (stage r k) 7 = Roles.procAddr who)
    (fromUser : reg (stage r k) 6 = src) (buf : reg (stage r k) 2 = pathA)
    (leaf : reg (stage r k) 9 = leafA) (dir : reg (stage r k) 1 = p) (idx : reg (stage r k) 8 = q)
    (pg : CharPages (r.state k).cpu.external who src 256)
    (path : UserPath (r.state k).cpu.external who src xs) (nonempty : 0 < xs.length)
    (tree : Tree (r.state k).cpu.external) (cur : cwd (r.state k).cpu.external who < 256)
    (w : Workspace (r.state k).cpu.external (workPtr (reg (stage r k) 4)))
    (out : Outputs (r.state k).cpu.external (workPtr (reg (stage r k) 4)) p q) :
    let ans := resolvePath (r.state k).cpu.external who xs
    ∃ j, SyscallResult r k j root ret (reg (stage r k) 4) (status ans)
        (ResolveWrites (reg (stage r k) 4) p q) ∧ Published (r.state j).cpu.external p q ans ∧
      Preserved r k j .none := by
  let top := reg (stage r k) 4
  let sp := workPtr top
  have bf := pathBuffer w.data
  obtain ⟨a,n,lim,z⟩ := loadPath o h map proc fromUser buf pg bf
  obtain ⟨count,rv,copied⟩ := copied_name path z.reply
  have fit := path.bound
  have lo : 0x1200000 ≤ top.toNat := h.stack.words.first.lo
  have hi : top.toNat + 8 ≤ 0x1600000 := h.stack.words.first.hi
  have bl := bf.hi
  have al := bf.lo
  have mp := z.flow.mapped map (by
    intro x table
    have l : 0x1a00000 ≤ x.toNat := table.1
    rintro (a|a) <;> have := a.2 <;> unfold top at hi <;> omega)
  obtain ⟨reach,ax,keep,fl,mp'⟩ := nonemptyBranch o z.dest mp z.buf (bf.move z.flow) rv fit copied
    (path.nz _ nonempty)
  let s := Code.initial r (a+5) 0x203f57
  have real : Realized s := ⟨_,_,_,o,reach,mp',beginView⟩
  have all := z.flow.trans (fl.allow (fun _ h => False.elim h))
  have regs : Kept sp p q s :=
    ⟨(keep 4 (by decide)).trans z.ptr,(keep 5 (by decide)).trans (z.framePtr.trans (workBp top)),
     (keep 12 (by decide)).trans z.buf,(keep 3 (by decide)).trans (z.leafPtr.trans leaf),
     (keep 15 (by decide)).trans (z.dirPtr.trans dir),(keep 14 (by decide)).trans (z.idxPtr.trans idx)⟩
  have same : SameTables (r.state k).cpu.external s.ram := by
    intro x hx
    have := hx.2
    apply all.frame _ (.inl (by omega))
    rintro (bad|bad) <;> have := bad.1 <;> omega
  have ident : memLoad s.ram (sp + num 16) 64 = Roles.procAddr who := by
    have := w.high
    have := displaced sp 16 (by unfold sp top; omega)
    refine (flowMemLoadEq fl (sp + num 16) 64 (by unfold sp top at *; omega) (fun _ _ => id)).trans ?_
    unfold sp top
    rw [localProcess]; exact z.whoPtr
  have bytes : HoldsName s.ram pathA xs := by
    intro i hi
    have := locPath (i := i) (by omega)
    exact (flowMemLoadEq fl (pathA + num i) 8 (by omega) (fun _ _ => id)).trans (copied _ hi)
  obtain ⟨t,steps,dest,ptr,ans,pub⟩ := resolverBody (s := s) rfl (roomMove w all) regs ident ax
    same (outMove out all) real bytes path nonempty tree cur
  obtain ⟨l,y⟩ := steps.run o reach mp' beginView
  have u : Segment r a l root (actions sp p q) t :=
    ⟨y.reach,y.model,(fl.allow (fun _ h => False.elim h)).trans y.flow,y.map⟩
  exact unwind o h z.toCopied out w (resolve_bounded tree cur xs) lim u dest ptr ans pub

end End
namespace Spec
variable {s : View} {m : Ram} {i n : Nat} {x : Word} {who : Fin 16} {src : Word}
private theorem Window.cell (w : Window m sp)
    (lo : sp.toNat - 280 ≤ x.toNat) (hi : x.toNat ≤ sp.toNat) : Cell m x := by
  have := w.lo
  have := w.hi
  exact ⟨by omega,by omega,fun j hj => by
    have := Pipes.small_add (a := x) (i := j) (by omega)
    exact w.stack _ (by omega) (by omega)⟩

private theorem Window.space (w : Window m sp)
    (lo : sp.toNat - 280 + 8*n ≤ x.toNat) (hi : x.toNat ≤ sp.toNat) : Space m x n := by
  induction n generalizing x with
  | zero => exact True.intro
  | succ n ih =>
    have := w.lo
    have e := sub8_toNat (a := x) (by omega)
    exact ⟨w.cell (by omega) (by omega),ih (by omega) (by omega)⟩

private theorem Window.move (w : Window (r.state k).cpu.external sp)
    (f : Flow r k l P) : Window (r.state l).cpu.external sp := by
  have := w.hi
  exact ⟨w.lo,w.hi,fun z a b => f.live z (.inl (by omega)) (w.stack z a b)⟩

private theorem pushFrame (w : Window (r.state k).cpu.external sp)
    (z : Segment r k l root (StackPart sp) s) (depth : Nat)
    (eq : s.g 4 - 8 = sp - num depth) (bd : 8 ≤ depth ∧ depth ≤ 280) :
    StackSlot s (locked (StackPart sp)) := by
  have := w.lo
  have := w.hi
  have d := num_small (i := depth) (by omega)
  have val : (s.g 4 - 8).toNat = sp.toNat - depth := by
    rw [eq,sub_word_toNat (by omega),d]
  have c : Cell (r.state l).cpu.external (s.g 4 - 8) := (w.move z.flow).cell (by omega) (by omega)
  refine ⟨⟨c.lo,c.hi,?_⟩,?_⟩
  · intro j hj
    rw [← z.model.mem (s.g 4 - 8 + BitVec.ofNat 64 j) (.inl (by rw [Pipes.small_add (by omega)]; omega))]
    exact c.live j hj
  · intro j hj
    have := Pipes.small_add (a := s.g 4 - 8) (i := j) (by omega)
    refine ⟨⟨by omega,by omega⟩,fun bad => ?_⟩
    have : 0x1a00000 ≤ (s.g 4 - 8 + BitVec.ofNat 64 j).toNat := bad.1
    omega

private theorem atReturn (w : Window m sp) {frame : Nat} (lim : frame ≤ 256)
    (pos : x = sp - num frame) : Cell m x := by
  have := w.lo
  have d := num_small (i := frame) (by omega)
  have val : x.toNat = sp.toNat - frame := by rw [pos,sub_word_toNat (by omega),d]
  exact w.cell (by omega) (by omega)

private theorem depthBounds (c : Caller) : 8 ≤ c.depth ∧ c.depth ≤ 96 := by
  cases c <;> decide

private theorem nestedEntry (c : Caller) (w : Window (r.state k).cpu.external (reg (stage r k) 4))
    (z : Segment r k l root (StackPart (reg (stage r k) 4)) s)
    (pc : s.pc = 0x203f10) (ptr : s.g 4 = reg (stage r k) 4 - num c.depth)
    (retVal : memLoad s.ram (s.g 4) 64 = c.back) :
    Entering r l root 0x203f10 c.back 23 := by
  have a := w.move z.flow
  have b := depthBounds c
  have low := w.lo
  have lim := w.hi
  have nv := num_small (i := c.depth) (by omega)
  have val : (s.g 4).toNat = (reg (stage r k) 4).toNat - c.depth := by
    rw [ptr,sub_word_toNat (by omega),nv]
  refine ⟨z.dest pc,Stack.start ?_ ?_,by cases c <;> decide⟩
  · rw [z.model.regs]
    exact a.space (by omega) (by omega)
  · rw [z.model.regs]
    refine ⟨a.cell (by omega) (by omega),?_⟩
    refine (memLoad_eq_of_bytes _ s.ram _ _ ?_).trans retVal
    intro i hi
    exact z.model.mem (s.g 4 + BitVec.ofNat 64 i) (.inl (by rw [Pipes.small_add (by omega)]; omega))

private theorem pushedRet (z : Segment r k l root P s) (pc ret : Word) :
    memLoad (s.push pc ret).ram ((s.push pc ret).g 4) 64 = ret := by
  have _ := z.reach
  exact memLoad_memStore s.ram (s.g 4 - 8) (by decide) (by decide) ret

private theorem errorBranch (c : Caller) (o : Ordinary r) (h : Reached r k root c.back)
    (map : Direct.Mapped r k root) (bad : reg (stage r k) 0 ≠ 0) :
    Reached r (k+2) root c.epilogue ∧ reg (stage r (k+2)) 0 = reg (stage r k) 0 ∧
    reg (stage r (k+2)) 4 = reg (stage r k) 4 ∧ Flow r k (k+2) (fun _ => False) ∧
    Direct.Mapped r (k+2) root := by
  let x := reg (stage r k) 0
  have flag : ((x &&& x) == 0) = false := by simp; exact bad
  have z := beginSegment (fun _ => False) h map
  cases c with
  | exec =>
    have y := z.next o i205039 rfl trivial
    have f := y.next o i20503c rfl rfl
    refine ⟨f.dest ?_,f.model.regs 0,f.model.regs 4,f.flow,f.map⟩
    change (if ((x &&& x) == 0) then 0x205047#64 else 0x20503e) = _
    rw [flag]; rfl
  | stat =>
    have y := z.next o i204282 rfl trivial
    have f := y.next o i204285 rfl rfl
    refine ⟨f.dest ?_,f.model.regs 0,f.model.regs 4,f.flow,f.map⟩
    change (if !((x &&& x) == 0) then 0x204302#64 else 0x204287) = _
    rw [flag]; rfl
  | chmod =>
    have y := z.next o i204342 rfl trivial
    have f := y.next o i204345 rfl rfl
    refine ⟨f.dest ?_,f.model.regs 0,f.model.regs 4,f.flow,f.map⟩
    change (if ((x &&& x) == 0) then 0x204358#64 else 0x204347) = _
    rw [flag]; rfl
  | mkdir =>
    have y := z.next o i204628 rfl trivial
    have f := y.next o i20462b rfl rfl
    refine ⟨f.dest ?_,f.model.regs 0,f.model.regs 4,f.flow,f.map⟩
    change (if ((x &&& x) == 0) then 0x204644#64 else 0x20462d) = _
    rw [flag]; rfl

set_option maxHeartbeats 100000 in
private theorem outerRet (c : Caller) (o : Ordinary r) (h : Reached r k root c.epilogue)
    (map : Direct.Mapped r k root) (w : Window (r.state k).cpu.external sp)
    (rsp : reg (stage r k) 4 = sp - num c.depth + 8)
    (top : memLoad (r.state k).cpu.external sp 64 = ret) (low : ret.toNat < 2^32) :
    ∃ l, Reached r l root ret ∧ reg (stage r l) 4 = sp + 8 ∧
      reg (stage r l) 0 = reg (stage r k) 0 ∧ Flow r k l (fun _ => False) := by
  have z0 := beginSegment (fun _ => False) h map
  let st := reg (stage r k) 4
  cases c with
  | exec =>
    have z1 := z0.next o i20503e rfl trivial
    have p1 : st + 16#64 = sp - num 24 := by
      unfold st
      rw [rsp]
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
      exact congrArg (sp + ·) (by decide)
    have z2 := z1.next o i205042 rfl (atReturn w (frame := 24) (by decide) p1)
    have p2 : st + 16#64 + 8 = sp - num 16 := by
      unfold st
      rw [rsp]
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
      exact congrArg (sp + ·) (by decide)
    have z3 := z2.next o i205043 rfl (atReturn w (frame := 16) (by decide) p2)
    have p3 : st + 16#64 + 8 + 8 = sp - num 8 := by
      unfold st
      rw [rsp]
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
      exact congrArg (sp + ·) (by decide)
    have z4 := z3.next o i205045 rfl (atReturn w (frame := 8) (by decide) p3)
    have p4 : st + 16#64 + 8 + 8 + 8 = sp := by
      unfold st
      rw [rsp]
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
      refine Eq.trans ?_ (BitVec.add_zero sp)
      exact congrArg (sp + ·) (by decide)
    have pc : memLoad (r.state k).cpu.external (st + 16#64 + 8 + 8 + 8) 64 = ret := by rw [p4,top]
    have endCell : Cell (r.state k).cpu.external (st + 16#64 + 8 + 8 + 8) := by
      rw [p4]
      exact w.cell (by omega) (Nat.le_refl _)
    have low' : (memLoad (r.state k).cpu.external (st + 16#64 + 8 + 8 + 8) 64).toNat < 2^32 := by rw [pc]; exact low
    have done := z4.next o i205046 rfl ⟨endCell,low'⟩
    exact ⟨_,done.dest pc,(done.model.regs 4).trans (congrArg (· + 8) p4),
      done.model.regs 0,done.flow⟩
  | stat =>
    have z1 := z0.next o i204302 rfl trivial
    have p1 : st + 48#64 = sp - num 24 := by
      unfold st
      rw [rsp]
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
      exact congrArg (sp + ·) (by decide)
    have z2 := z1.next o i204306 rfl (atReturn w (frame := 24) (by decide) p1)
    have p2 : st + 48#64 + 8 = sp - num 16 := by
      unfold st
      rw [rsp]
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
      exact congrArg (sp + ·) (by decide)
    have z3 := z2.next o i204307 rfl (atReturn w (frame := 16) (by decide) p2)
    have p3 : st + 48#64 + 8 + 8 = sp - num 8 := by
      unfold st
      rw [rsp]
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
      exact congrArg (sp + ·) (by decide)
    have z4 := z3.next o i204309 rfl (atReturn w (frame := 8) (by decide) p3)
    have p4 : st + 48#64 + 8 + 8 + 8 = sp := by
      unfold st
      rw [rsp]
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
      refine Eq.trans ?_ (BitVec.add_zero sp)
      exact congrArg (sp + ·) (by decide)
    have pc : memLoad (r.state k).cpu.external (st + 48#64 + 8 + 8 + 8) 64 = ret := by rw [p4,top]
    have endCell : Cell (r.state k).cpu.external (st + 48#64 + 8 + 8 + 8) := by
      rw [p4]
      exact w.cell (by omega) (Nat.le_refl _)
    have low' : (memLoad (r.state k).cpu.external (st + 48#64 + 8 + 8 + 8) 64).toNat < 2^32 := by rw [pc]; exact low
    have done := z4.next o i20430a rfl ⟨endCell,low'⟩
    exact ⟨_,done.dest pc,(done.model.regs 4).trans (congrArg (· + 8) p4),
      done.model.regs 0,done.flow⟩
  | chmod =>
    have z1 := z0.next o i204347 rfl trivial
    have p1 : st + 16#64 = sp - num 24 := by
      unfold st
      rw [rsp]
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
      exact congrArg (sp + ·) (by decide)
    have z2 := z1.next o i20434b rfl (atReturn w (frame := 24) (by decide) p1)
    have p2 : st + 16#64 + 8 = sp - num 16 := by
      unfold st
      rw [rsp]
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
      exact congrArg (sp + ·) (by decide)
    have z3 := z2.next o i20434c rfl (atReturn w (frame := 16) (by decide) p2)
    have p3 : st + 16#64 + 8 + 8 = sp - num 8 := by
      unfold st
      rw [rsp]
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
      exact congrArg (sp + ·) (by decide)
    have z4 := z3.next o i20434e rfl (atReturn w (frame := 8) (by decide) p3)
    have p4 : st + 16#64 + 8 + 8 + 8 = sp := by
      unfold st
      rw [rsp]
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
      refine Eq.trans ?_ (BitVec.add_zero sp)
      exact congrArg (sp + ·) (by decide)
    have pc : memLoad (r.state k).cpu.external (st + 16#64 + 8 + 8 + 8) 64 = ret := by rw [p4,top]
    have endCell : Cell (r.state k).cpu.external (st + 16#64 + 8 + 8 + 8) := by
      rw [p4]
      exact w.cell (by omega) (Nat.le_refl _)
    have low' : (memLoad (r.state k).cpu.external (st + 16#64 + 8 + 8 + 8) 64).toNat < 2^32 := by rw [pc]; exact low
    have done := z4.next o i20434f rfl ⟨endCell,low'⟩
    exact ⟨_,done.dest pc,(done.model.regs 4).trans (congrArg (· + 8) p4),
      done.model.regs 0,done.flow⟩
  | mkdir =>
    have z1 := z0.next o i20462d rfl trivial
    have p1 : st + 40#64 = sp - num 48 := by
      unfold st
      rw [rsp]
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
      exact congrArg (sp + ·) (by decide)
    have z2 := z1.next o i204631 rfl (atReturn w (frame := 48) (by decide) p1)
    have p2 : st + 40#64 + 8 = sp - num 40 := by
      unfold st
      rw [rsp]
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
      exact congrArg (sp + ·) (by decide)
    have z3 := z2.next o i204632 rfl (atReturn w (frame := 40) (by decide) p2)
    have p3 : st + 40#64 + 8 + 8 = sp - num 32 := by
      unfold st
      rw [rsp]
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
      exact congrArg (sp + ·) (by decide)
    have z4 := z3.next o i204634 rfl (atReturn w (frame := 32) (by decide) p3)
    have p4 : st + 40#64 + 8 + 8 + 8 = sp - num 24 := by
      unfold st
      rw [rsp]
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
      exact congrArg (sp + ·) (by decide)
    have z5 := z4.next o i204636 rfl (atReturn w (frame := 24) (by decide) p4)
    have p5 : st + 40#64 + 8 + 8 + 8 + 8 = sp - num 16 := by
      unfold st
      rw [rsp]
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
      exact congrArg (sp + ·) (by decide)
    have z6 := z5.next o i204638 rfl (atReturn w (frame := 16) (by decide) p5)
    have p6 : st + 40#64 + 8 + 8 + 8 + 8 + 8 = sp - num 8 := by
      unfold st
      rw [rsp]
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
      exact congrArg (sp + ·) (by decide)
    have z7 := z6.next o i20463a rfl (atReturn w (frame := 8) (by decide) p6)
    have p7 : st + 40#64 + 8 + 8 + 8 + 8 + 8 + 8 = sp := by
      unfold st
      rw [rsp]
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
      refine Eq.trans ?_ (BitVec.add_zero sp)
      exact congrArg (sp + ·) (by decide)
    have pc : memLoad (r.state k).cpu.external (st + 40#64 + 8 + 8 + 8 + 8 + 8 + 8) 64 = ret := by rw [p7,top]
    have endCell : Cell (r.state k).cpu.external (st + 40#64 + 8 + 8 + 8 + 8 + 8 + 8) := by
      rw [p7]
      exact w.cell (by omega) (Nat.le_refl _)
    have low' : (memLoad (r.state k).cpu.external (st + 40#64 + 8 + 8 + 8 + 8 + 8 + 8) 64).toNat < 2^32 := by rw [pc]; exact low
    have done := z7.next o i20463b rfl ⟨endCell,low'⟩
    exact ⟨_,done.dest pc,(done.model.regs 4).trans (congrArg (· + 8) p7),
      done.model.regs 0,done.flow⟩

private theorem stackStable (w : Window (r.state k).cpu.external sp)
    (fl : Flow r k l (StackPart sp)) : High (r.state l).cpu.external (r.state k).cpu.external := by
  intro x hx
  apply fl.frame x (.inr hx)
  intro bad
  have := w.hi
  have := bad.2
  unfold remoteByte at hx
  omega

private theorem pageKeep (w : Window (r.state k).cpu.external sp)
    (fl : Flow r k l (StackPart sp)) (pg : CharPages (r.state k).cpu.external who src 256) :
    CharPages (r.state l).cpu.external who src 256 := by
  apply pg.move _ (stackStable w fl)
  intro x hx
  exact fl.frame x (.inl (by omega)) (fun bad => by have := bad.1; omega)

end Spec
namespace End
open Spec
variable {s t u : View} {m m' : Ram} {i n j : Nat} {x y : Word}
variable {xs : Spec.Bytes} {src dst : Word} {who : Fin 16} {c : Caller}

def parentSlot (c : Caller) (sp : Word) : Word :=
  sp - 8 + (if c = .mkdir then 0xffffffffffffffcc else 0xffffffffffffffe8)

def targetSlot (c : Caller) (sp : Word) : Word :=
  sp - 8 + (if c = .mkdir then 0xffffffffffffffd0 else 0xffffffffffffffec)

private def saved3 (c : Caller) (proc arg : Word) : Word :=
  match c with
  | .exec | .stat => arg
  | .chmod | .mkdir => proc

private def saved14 (c : Caller) (proc arg : Word) : Word :=
  match c with
  | .exec | .stat => proc
  | .chmod | .mkdir => arg

private structure Arguments (c : Caller) (top proc arg : Word) (g : Gpr → Word) : Prop where
  bp : g 5 = top - 8
  dir : g 1 = parentSlot c top
  idx : g 8 = targetSlot c top
  leaf : g 9 = leafA
  r3 : g 3 = saved3 c proc arg
  r14 : g 14 = saved14 c proc arg

private structure AtResolver (r : KernelRun) (k l : Nat) (root : Word) (c : Caller) : Prop
    extends Nested r k l root c where
  args : Arguments c (reg (stage r k) 4) (reg (stage r k) 7) (reg (stage r k) 2) (reg (stage r l))
private structure CallRegisters (r : KernelRun) (k : Nat) (c : Caller) (s : View) : Prop where
  pc : s.pc = c.last.pc
  ptr : s.g 4 - 8 = reg (stage r k) 4 - num c.depth
  proc : s.g 7 = reg (stage r k) 7
  src : s.g 6 = reg (stage r k) 6
  buf : s.g 2 = 0x629300

  args : Arguments c (reg (stage r k) 4) (reg (stage r k) 7) (reg (stage r k) 2) s.g
private theorem registerCall (c : Caller) (o : Ordinary r)
    (w : Window (r.state k).cpu.external (reg (stage r k) 4))
    (z : Segment r k l root (StackPart (reg (stage r k) 4)) s)
    (a : CallRegisters r k c s) : AtResolver r k (l+1) root c := by
  have b := depthBounds c
  have valid := pushFrame w z c.depth a.ptr (by omega)
  have step : Segment r k (l+1) root (StackPart (reg (stage r k) 4)) (s.push 0x203f10 c.back) := by
    have guard : c.last.guard s (locked (StackPart (reg (stage r k) 4))) := by
      cases c <;> exact valid
    have f := z.next o c.last a.pc guard
    cases c <;> exact f
  have g (j : Gpr) (ne : j ≠ 4) : reg (stage r (l+1)) j = s.g j :=
    (step.model.regs j).trans (ite_eq_right ne)
  refine ⟨⟨nestedEntry c w step rfl a.ptr (pushedRet z _ _),step.map,step.flow,
    (step.model.regs 4).trans a.ptr,(g 7 (by decide)).trans a.proc,(g 6 (by decide)).trans a.src,
    (g 2 (by decide)).trans a.buf⟩,?_⟩
  exact ⟨(g 5 (by decide)).trans a.args.bp,(g 1 (by decide)).trans a.args.dir,
    (g 8 (by decide)).trans a.args.idx,(g 9 (by decide)).trans a.args.leaf,
    (g 3 (by decide)).trans a.args.r3,(g 14 (by decide)).trans a.args.r14⟩

set_option maxHeartbeats 150000 in
private theorem enter_exec (o : Ordinary r) (h : Reached r k root 0x205010)
    (map : Direct.Mapped r k root) (w : Window (r.state k).cpu.external (reg (stage r k) 4))
    :
    AtResolver r k (k+12) root .exec := by
  let sp := reg (stage r k) 4
  have z0 := beginSegment (StackPart sp) h map
  have z1 := z0.next o i205010 rfl (pushFrame w z0 8 rfl (by decide))
  have z2 := z1.next o i205011 rfl trivial
  have z3 := z2.next o i205014 rfl (pushFrame w z2 16 (by
    change sp - 8 - 8 = sp - num 16
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)) (by decide))
  have z4 := z3.next o i205016 rfl (pushFrame w z3 24 (by
    change sp - 8 - 8 - 8 = sp - num 24
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)) (by decide))
  have z5 := z4.next o i205017 rfl trivial
  have z6 := z5.next o i20501b rfl trivial
  have z7 := z6.next o i20501e rfl trivial
  have z8 := z7.next o i205021 rfl trivial
  have z9 := z8.next o i205025 rfl trivial
  have z10 := z9.next o i205029 rfl trivial
  have z11 := z10.next o i20502e rfl trivial
  have ptr : sp - 8 - 8 - 8 - 0x10#64 - 8 = sp - num 48 := by
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  exact registerCall .exec o w z11 ⟨rfl,ptr,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

set_option maxHeartbeats 150000 in
private theorem enter_stat (o : Ordinary r) (h : Reached r k root 0x204250)
    (map : Direct.Mapped r k root) (w : Window (r.state k).cpu.external (reg (stage r k) 4))
    (cap : LowArea (r.state k).cpu.external (fsFlag r k) 4)
    (on : memLoad (r.state k).cpu.external (fsFlag r k) 32 ≠ 0) :
    AtResolver r k (k+14) root .stat := by
  let sp := reg (stage r k) 4
  have z0 := beginSegment (StackPart sp) h map
  have z1 := z0.next o i204250 rfl (areaRead cap rfl)
  have z2 := z1.next o i204257 rfl rfl
  have z3 := z2.next o i204259 (nextByNe on) (pushFrame w z2 8 rfl (by decide))
  have z4 := z3.next o i20425a rfl trivial
  have z5 := z4.next o i20425d rfl (pushFrame w z4 16 (by
    change sp - 8 - 8 = sp - num 16
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)) (by decide))
  have z6 := z5.next o i20425f rfl (pushFrame w z5 24 (by
    change sp - 8 - 8 - 8 = sp - num 24
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)) (by decide))
  have z7 := z6.next o i204260 rfl trivial
  have z8 := z7.next o i204264 rfl trivial
  have z9 := z8.next o i204267 rfl trivial
  have z10 := z9.next o i20426b rfl trivial
  have z11 := z10.next o i20426f rfl trivial
  have z12 := z11.next o i204274 rfl trivial
  have z13 := z12.next o i20427a rfl trivial
  have ptr : sp - 8 - 8 - 8 - 0x30#64 - 8 = sp - num 80 := by
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  exact registerCall .stat o w z13 ⟨rfl,ptr,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

set_option maxHeartbeats 150000 in
private theorem enter_chmod (o : Ordinary r) (h : Reached r k root 0x204310)
    (map : Direct.Mapped r k root) (w : Window (r.state k).cpu.external (reg (stage r k) 4))
    (cap : LowArea (r.state k).cpu.external (fsFlag r k) 4)
    (on : memLoad (r.state k).cpu.external (fsFlag r k) 32 ≠ 0) :
    AtResolver r k (k+14) root .chmod := by
  let sp := reg (stage r k) 4
  have z0 := beginSegment (StackPart sp) h map
  have z1 := z0.next o i204310 rfl (areaRead cap rfl)
  have z2 := z1.next o i204317 rfl rfl
  have z3 := z2.next o i204319 (nextByNe on) (pushFrame w z2 8 rfl (by decide))
  have z4 := z3.next o i20431a rfl trivial
  have z5 := z4.next o i20431d rfl (pushFrame w z4 16 (by
    change sp - 8 - 8 = sp - num 16
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)) (by decide))
  have z6 := z5.next o i20431f rfl (pushFrame w z5 24 (by
    change sp - 8 - 8 - 8 = sp - num 24
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)) (by decide))
  have z7 := z6.next o i204320 rfl trivial
  have z8 := z7.next o i204324 rfl trivial
  have z9 := z8.next o i204327 rfl trivial
  have z10 := z9.next o i20432a rfl trivial
  have z11 := z10.next o i20432e rfl trivial
  have z12 := z11.next o i204332 rfl trivial
  have z13 := z12.next o i204337 rfl trivial
  have ptr : sp - 8 - 8 - 8 - 0x10#64 - 8 = sp - num 48 := by
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  exact registerCall .chmod o w z13 ⟨rfl,ptr,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

set_option maxHeartbeats 150000 in
private theorem enter_mkdir (o : Ordinary r) (h : Reached r k root 0x2045f0)
    (map : Direct.Mapped r k root) (w : Window (r.state k).cpu.external (reg (stage r k) 4))
    (cap : LowArea (r.state k).cpu.external (fsFlag r k) 4)
    (on : memLoad (r.state k).cpu.external (fsFlag r k) 32 ≠ 0) :
    AtResolver r k (k+17) root .mkdir := by
  let sp := reg (stage r k) 4
  have z0 := beginSegment (StackPart sp) h map
  have z1 := z0.next o i2045f0 rfl (areaRead cap rfl)
  have z2 := z1.next o i2045f7 rfl rfl
  have z3 := z2.next o i2045f9 (nextByNe on) (pushFrame w z2 8 rfl (by decide))
  have z4 := z3.next o i2045fa rfl trivial
  have z5 := z4.next o i2045fd rfl (pushFrame w z4 16 (by
    change sp - 8 - 8 = sp - num 16
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)) (by decide))
  have z6 := z5.next o i2045ff rfl (pushFrame w z5 24 (by
    change sp - 8 - 8 - 8 = sp - num 24
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)) (by decide))
  have z7 := z6.next o i204601 rfl (pushFrame w z6 32 (by
    change sp - 8 - 8 - 8 - 8 = sp - num 32
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)) (by decide))
  have z8 := z7.next o i204603 rfl (pushFrame w z7 40 (by
    change sp - 8 - 8 - 8 - 8 - 8 = sp - num 40
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)) (by decide))
  have z9 := z8.next o i204605 rfl (pushFrame w z8 48 (by
    change sp - 8 - 8 - 8 - 8 - 8 - 8 = sp - num 48
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)) (by decide))
  have z10 := z9.next o i204606 rfl trivial
  have z11 := z10.next o i20460a rfl trivial
  have z12 := z11.next o i20460d rfl trivial
  have z13 := z12.next o i204611 rfl trivial
  have z14 := z13.next o i204615 rfl trivial
  have z15 := z14.next o i20461a rfl trivial
  have z16 := z15.next o i204620 rfl trivial
  have ptr : sp - 8 - 8 - 8 - 8 - 8 - 8 - 0x28#64 - 8 = sp - num 96 := by
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  exact registerCall .mkdir o w z16 ⟨rfl,ptr,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

private theorem enterAll (c : Caller) (o : Ordinary r) (h : Reached r k root c.entry)
    (map : Direct.Mapped r k root) (w : Window (r.state k).cpu.external (reg (stage r k) 4))
    (on : c.enabled (r.state k).cpu.external (reg (stage r k) 7)) :
    ∃ l, AtResolver r k l root c := by
  cases c with
  | exec => exact ⟨_,enter_exec o h map w⟩
  | stat => exact ⟨_,enter_stat o h map w (on (by decide)).1 (on (by decide)).2⟩
  | chmod => exact ⟨_,enter_chmod o h map w (on (by decide)).1 (on (by decide)).2⟩
  | mkdir => exact ⟨_,enter_mkdir o h map w (on (by decide)).1 (on (by decide)).2⟩

private theorem SameTables.parentEq (a : SameTables m m') (l : i < 256) : up m' i = up m i :=
  congrArg BitVec.toNat (a.node l 24 32 (by decide))

private theorem SameTables.tree (a : SameTables m m') (tree : Tree m) : Tree m' := by
  obtain ⟨rank,bd,dec⟩ := tree.acyclic
  refine ⟨(a.parentEq (by decide)).trans tree.root,fun i l => ?_,rank,bd,fun i l nz => ?_⟩
  · rw [a.parentEq l]; exact tree.bound i l
  · rw [a.parentEq l]; exact dec i l nz

private theorem SameTables.walkEq (a : SameTables m m') (tree : Tree m) (who : Fin 16)
    (l : i < 256) (ls : List Spec.Bytes) : Spec.walk m' who i ls = Spec.walk m who i ls := by
  induction ls generalizing i with
  | nil => rw [Spec.walk,Spec.walk,Spec.self,Spec.self,a.parentEq l]
  | cons x xs ih =>
    rw [Spec.walk,Spec.walk]
    by_cases long : 60 < x.length
    · rw [ite_eq_left long,ite_eq_left long]
    have eq : Spec.choose m' i x = Spec.choose m i x := by
      unfold Spec.choose; rw [a.parentEq l,a.child _ (by omega)]
    have leaf : finishLeaf m' i x = finishLeaf m i x := by
      unfold finishLeaf Spec.self
      rw [a.parentEq l,a.parentEq (tree.bound i l),a.child _ (by omega)]
    rw [a.check who l,eq,leaf]
    cases e : Spec.choose m i x with
    | none => rfl
    | some j => simp only [ih (choose_bounded tree l x e)]

private theorem SameTables.path (a : SameTables m m') (tree : Tree m)
    (l : cwd m who < 256) (xs : Spec.Bytes) : resolvePath m' who xs = resolvePath m who xs := by
  have eq : cwd m' who = cwd m who := congrArg BitVec.toNat (a.proc who 0x2d4 (by decide))
  have lim : origin m who xs < 256 := by unfold origin; split <;> omega
  have start : origin m' who xs = origin m who xs := by unfold origin; rw [eq]
  unfold resolvePath
  rw [start,a.walkEq tree who lim]

private theorem frameBounds (c : Caller) (w : Window m sp) :
    let bot := sp - num c.depth
    let dir := parentSlot c sp
    let idx := targetSlot c sp
    (bot.toNat + c.depth = sp.toNat) ∧ bot.toNat + 8 ≤ dir.toNat ∧
      dir.toNat + 4 = idx.toNat ∧ idx.toNat + 4 ≤ sp.toNat := by
  have ld := depthBounds c
  have lo := w.lo
  have nv := num_small (i := c.depth) (by omega)
  have bot : (sp - num c.depth).toNat + c.depth = sp.toNat := by
    rw [sub_word_toNat (by omega),nv]; omega
  have adr (n : Nat) (d : Word) (h : n ≤ 96) (e : -(8 : Word) + d = -(num n)) :
      (sp - 8 + d).toNat + n = sp.toNat := by
    have sub : sp - 8 + d = sp - num n := by
      rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg,e]
    have := num_small (i := n) (by omega)
    rw [sub,sub_word_toNat (by omega),this]; omega
  refine ⟨bot,?_⟩
  cases c <;> simp only [parentSlot,targetSlot,Caller.depth,reduceCtorEq,↓reduceIte] at bot ⊢
  all_goals
    have := adr 32 0xffffffffffffffe8 (by decide) rfl
    have := adr 28 0xffffffffffffffec (by decide) rfl
    have := adr 60 0xffffffffffffffcc (by decide) rfl
    have := adr 56 0xffffffffffffffd0 (by decide) rfl
    omega

private theorem subFrame (c : Caller) (w : Window m sp) (d : Data m) :
    Workspace m (workPtr (sp - num c.depth)) ∧
      Outputs m (workPtr (sp - num c.depth)) (parentSlot c sp) (targetSlot c sp) := by
  obtain ⟨bd,pd,pq,qs⟩ := frameBounds c w
  have := depthBounds c
  have := w.lo
  have := w.hi
  have work := workNat (sp - num c.depth) (by omega)
  refine ⟨⟨d,by omega,by omega,fun x l u => w.stack x (by omega) (by omega)⟩,?_,?_,
    by omega,by omega,.inl (by omega)⟩
  · exact w.stack.area (by omega) (by omega) (by omega) (by omega)
  · exact w.stack.area (by omega) (by omega) (by omega) (by omega)

def CallerWrites (sp x : Word) := StackPart sp x ∨ pathBuffers x

private theorem outside (w : Window m sp) (x : Word) (hit : CallerWrites sp x) :
    (0x1200000 ≤ x.toNat ∧ x.toNat < sp.toNat) ∨
      (0x629300 ≤ x.toNat ∧ x.toNat < 0x62943d) := by
  have := w.lo
  rcases hit with s|a|a
  · exact .inl s
  · exact .inr ⟨a.1,Nat.lt_of_lt_of_le a.2 (by decide)⟩
  exact .inr ⟨Nat.le_trans (by decide) a.1,a.2⟩

private theorem callerMask {B : Word → Prop} {e : Edit} (w : Window m sp)
    (allow : ∀ x, pathBuffers x → B x) (x : Word) (hit : CallerWrites sp x) : Mask sp B e x := by
  have b := outside w x hit
  rcases hit with st|a
  · exact .inl st
  exact .inr (.inl ⟨by omega,allow _ a⟩)

private structure Returned (r : KernelRun) (k l : Nat) (root ret : Word) (c : Caller)
    (ans : Resolution) : Prop where
  dest : Reached r l root c.back
  map : Direct.Mapped r l root
  flow : Flow r k l (CallerWrites (reg (stage r k) 4))
  w : Window (r.state l).cpu.external (reg (stage r k) 4)
  data : Data (r.state l).cpu.external
  cell : Contains (r.state l).cpu.external (reg (stage r k) 4) ret
  ptr : reg (stage r l) 4 = reg (stage r k) 4 - num c.depth + 8
  bp : reg (stage r l) 5 = reg (stage r k) 4 - 8
  r3 : reg (stage r l) 3 = saved3 c (reg (stage r k) 7) (reg (stage r k) 2)
  r14 : reg (stage r l) 14 = saved14 c (reg (stage r k) 7) (reg (stage r k) 2)
  val : reg (stage r l) 0 = status ans
  pub : Published (r.state l).cpu.external (parentSlot c (reg (stage r k) 4))
    (targetSlot c (reg (stage r k) 4)) ans
  same : SameTables (r.state k).cpu.external (r.state l).cpu.external
  well : WellFormed ans

private theorem caller (c : Caller) (o : Ordinary r) (h : Reached r k root c.entry)
    (map : Direct.Mapped r k root) (w : Window (r.state k).cpu.external (reg (stage r k) 4))
    (cell : Contains (r.state k).cpu.external (reg (stage r k) 4) ret)
    (data : Data (r.state k).cpu.external) (cap : c ≠ .exec → hasFs (r.state k).cpu.external who)
    (proc : reg (stage r k) 7 = Roles.procAddr who) (arg : reg (stage r k) 6 = src)
    (pg : CharPages (r.state k).cpu.external who src 256)
    (path : UserPath (r.state k).cpu.external who src xs) (ne : 0 < xs.length)
    (tree : Tree (r.state k).cpu.external) (cur : cwd (r.state k).cpu.external who < 256) :
    ∃ l, Returned r k l root ret c (resolvePath (r.state k).cpu.external who xs) := by
  let top := reg (stage r k) 4
  have on : c.enabled (r.state k).cpu.external (reg (stage r k) 7) := by
    rw [proc]
    exact fun en => ⟨procField data who (n := 0x2c4) (by decide),cap en⟩
  obtain ⟨a,z⟩ := enterAll c o h map w on
  have same : SameTables (r.state k).cpu.external (r.state a).cpu.external := by
    intro x hx
    have := hx.2
    exact z.flow.frame _ (.inl (by omega)) (fun bad => by have := bad.1; omega)
  have input : UserPath (r.state a).cpu.external who src xs := by
    refine ⟨path.bound,path.nz,?_⟩
    intro j hj
    have := path.bound
    rw [pg.same (stackStable w z.flow) (by omega : j < 256),path.mapped _ hj]
  have here : cwd (r.state a).cpu.external who = cwd (r.state k).cpu.external who :=
    congrArg BitVec.toNat (same.proc who 0x2d4 (by decide))
  have sub := subFrame c (w.move z.flow) (data.move z.flow)
  rw [←z.sp] at sub
  obtain ⟨l,f,pub,_⟩ := resolve_user_direct o z.enter z.map (z.proc.trans proc) (z.src.trans arg)
    z.buf z.args.leaf z.args.dir z.args.idx (pageKeep w z.flow pg) input ne (same.tree tree)
    (by rw [here]; exact cur) sub.1 sub.2
  rw [same.path tree cur xs] at f pub
  have lo := w.lo
  have hi := w.hi
  obtain ⟨bound,dir,idx,endAt⟩ := frameBounds c w
  have := depthBounds c
  have fl : Flow r k l (CallerWrites top) := by
    refine (z.flow.allow (fun _ h => .inl h)).trans (f.flow.allow ?_)
    intro x hit
    rw [z.sp] at hit
    rcases hit with st|buf|d|j
    · exact .inl ⟨st.1,Nat.lt_of_lt_of_le st.2 (by unfold top; omega)⟩
    · exact .inr buf
    · unfold RangeMask at d; exact .inl ⟨by omega,by unfold top; omega⟩
    · unfold RangeMask at j; exact .inl ⟨by omega,by unfold top; omega⟩
  have keep (x : Word) (l : top.toNat ≤ x.toNat) : ¬ CallerWrites top x := by
    intro hit
    have := outside w x hit
    unfold top at l
    omega
  refine ⟨l,f.dest,fl.mapped map ?_,fl,w.move fl,data.move fl,?_,?_,?_,?_,?_,f.rax,pub,?_,
    resolve_bounded tree cur xs⟩
  · intro x hx
    have : 0x1a00000 ≤ x.toNat := hx.1
    exact keep x (by unfold top; omega)
  · exact cell.above (Nat.le_refl _) (fun x b e => fl.frame x (.inl e) (keep _ b))
  · rw [f.rsp,z.sp]
  · exact (f.callee 5 (by decide) (by decide)).trans z.args.bp
  · exact (f.callee 3 (by decide) (by decide)).trans z.args.r3
  · exact (f.callee 14 (by decide) (by decide)).trans z.args.r14
  · intro x hx
    have := hx.2
    exact fl.frame x (.inl (by omega)) (fun hit => by have := outside w x hit; omega)

private theorem errCode {e : Word} (w : WellFormed (.error e)) : e ≠ 0 := by
  rcases w with rfl|rfl|rfl|rfl <;> decide

private theorem errorRet {e : Word} (o : Ordinary r) (z : Returned r k l root ret c (.error e))
    (low : ret.toNat < 2^32) :
    ∃ j, Reached r j root ret ∧ reg (stage r j) 4 = reg (stage r k) 4 + 8 ∧
      reg (stage r j) 0 = e ∧ Flow r k j (CallerWrites (reg (stage r k) 4)) := by
  have eq : reg (stage r l) 0 = e := z.val
  obtain ⟨a,v,ptr,fl,mp⟩ := errorBranch c o z.dest z.map (by rw [eq]; exact errCode z.well)
  have w := z.w.move fl
  have cell := z.cell.above (Nat.le_refl _) (fun x _ hi => fl.frame x (.inl hi) id)
  obtain ⟨j,d,b,f,y⟩ := outerRet c o a mp w (ptr.trans z.ptr) cell.value low
  exact ⟨_,d,b,f.trans (v.trans eq),z.flow.trans ((fl.trans y).allow (fun _ h => False.elim h))⟩

private theorem execEq (a : SameTables m m') (who : Fin 16) (l : i < 256) :
    executable m' who i = executable m who i := by
  have mo : mode m' i = mode m i := a.node l 16 32 (by decide)
  have ow : Spec.owner m' i = Spec.owner m i := a.node l 20 32 (by decide)
  have id : uid m' who = uid m who := a.proc who 0x2bc (by decide)
  unfold executable
  rw [mo,ow,id]

private def execValue (m : Ram) (who : Fin 16) : Option Nat → Word
  | none => enoent
  | some i => if executable m who i then 0 else eacces

private theorem execValueEq {v : Option Nat} (a : SameTables m m') (who : Fin 16) (out : Word)
    (dir : Nat) (leaf : Spec.Bytes) (l : ∀ i, v = some i → i < 256) :
    execValue m' who v = (execResult m who out (.ok dir v leaf)).1 := by
  cases v with
  | none => rfl
  | some i =>
    rw [execValue,execEq a who (l i rfl),execResult]
    split <;> rfl

def ExecWrites (top out rv : Word) (x : Word) := CallerWrites top x ∨ rv = 0 ∧ RangeMask out 4 x

private theorem execFrame {out rv : Word} (w : Window (r.state k).cpu.external sp)
    (lo : 0x629300 ≤ out.toNat) (fl : Flow r k l (ExecWrites sp out rv)) : Preserved r k l .none := by
  apply preserve (sp := sp) (B := fun x => pathBuffers x ∨ RangeMask out 4 x)
  apply fl.allow
  rintro x (a|⟨_,hit⟩)
  · exact callerMask w (fun _ h => .inl h) x a
  exact .inr (.inl ⟨Nat.le_trans lo hit.1,.inr hit⟩)

theorem ramfs_resolve_exec_direct {out : Word} (o : Ordinary r) (h : Reached r k root 0x205010)
    (map : Direct.Mapped r k root) (w : Window (r.state k).cpu.external (reg (stage r k) 4))
    (cell : Contains (r.state k).cpu.external (reg (stage r k) 4) ret) (low : ret.toNat < 2^32)
    (data : Data (r.state k).cpu.external) (proc : reg (stage r k) 7 = Roles.procAddr who)
    (arg : reg (stage r k) 6 = src) (pg : CharPages (r.state k).cpu.external who src 256)
    (path : UserPath (r.state k).cpu.external who src xs) (ne : 0 < xs.length)
    (tree : Tree (r.state k).cpu.external) (cur : cwd (r.state k).cpu.external who < 256)
    (output : reg (stage r k) 2 = out) (dest : LowArea (r.state k).cpu.external out 4)
    (outside : 0x629300 ≤ out.toNat)
    (sep : (reg (stage r k) 4).toNat + 8 ≤ out.toNat ∨ out.toNat + 4 ≤ (reg (stage r k) 4).toNat - 40) :
    let m := (r.state k).cpu.external
    let ans := resolvePath m who xs
    let rv := (execResult m who out ans).1
    ∃ l, Complete r k l root ret rv .none (ExecWrites (reg (stage r k) 4) out rv) ∧
      (rv = 0 → ∃ d i leaf, ans = .ok d (some i) leaf ∧ i < 256 ∧ executable m who i = true ∧
        memLoad (r.state l).cpu.external out 32 = BitVec.ofNat 32 i) := by
  obtain ⟨a,z⟩ := caller .exec o h map w cell data (fun bad => False.elim (bad rfl))
    proc arg pg path ne tree cur
  dsimp only
  cases eq : resolvePath (r.state k).cpu.external who xs with
  | error e =>
    rw [eq] at z
    obtain ⟨l,d,ptr,val,fl⟩ := errorRet o z low
    have f := fl.allow (Q := ExecWrites (reg (stage r k) 4) out e) (fun _ h => .inl h)
    exact ⟨l,⟨d,ptr,val,f,execFrame w outside f⟩,fun bad => False.elim (errCode z.well bad)⟩
  | ok dir v leaf =>
    rw [eq] at z
    have idx : execTarget (r.state a).cpu.external (reg (stage r a) 5) = target32 v := by
      rw [execTarget,z.bp]; exact z.pub.2.1
    have r3 : reg (stage r a) 3 = out := z.r3.trans output
    have r14 : reg (stage r a) 14 = Roles.procAddr who := z.r14.trans proc
    have main : ∃ l, Reached r l root ret ∧ reg (stage r l) 4 = reg (stage r k) 4 + 8 ∧
        reg (stage r l) 0 = execValue (r.state a).cpu.external who v ∧
        (execValue (r.state a).cpu.external who v = 0 →
          memLoad (r.state l).cpu.external (reg (stage r a) 3) 32 = target32 v) ∧
        Flow r a l (fun x => execValue (r.state a).cpu.external who v = 0 ∧
          RangeMask (reg (stage r a) 3) 4 x) ∧ Preserved r a l .none := by
      cases v <;> exact exec_resolved o z.dest z.map z.w z.ptr z.bp z.cell low
        z.data r14 z.val idx z.well.2.1 (by rw [r3]; exact lowMove dest z.flow)
        (by rw [r3]; exact outside) (by rw [r3]; exact sep)
    obtain ⟨l,d,ptr,val,stored,fl,_⟩ := main
    let rv := execValue (r.state a).cpu.external who v
    have spec := execValueEq z.same who out dir leaf z.well.2.1
    change reg (stage r l) 0 = rv at val
    change rv = 0 → memLoad (r.state l).cpu.external (reg (stage r a) 3) 32 = target32 v at stored
    change Flow r a l (fun x => rv = 0 ∧ RangeMask (reg (stage r a) 3) 4 x) at fl
    rw [r3] at stored fl
    have full : Flow r k l (ExecWrites (reg (stage r k) 4) out rv) :=
      (z.flow.allow (fun _ h => .inl h)).trans (fl.allow (fun _ h => .inr h))
    rw [←spec]
    refine ⟨l,⟨d,ptr,val,full,execFrame w outside full⟩,?_⟩
    intro ok
    have zero := spec.symm.trans ok
    rw [← eq] at zero
    obtain ⟨d,i,nm,hit,bound,allowed,_⟩ := (exec_success tree cur xs out).mp zero
    rw [eq] at hit
    obtain ⟨rfl,rfl,rfl⟩ := Resolution.ok.inj hit
    exact ⟨_,_,_,rfl,bound,allowed,stored ok⟩

def ChmodReply (r : KernelRun) (k l : Nat) (root ret : Word) (who : Fin 16)
    (xs : Spec.Bytes) (req : Dword) :=
  let m := (r.state k).cpu.external
  let ans := chmodCall m who xs req
  let top := reg (stage r k) 4
  if ans.1 = 0 then
    ∃ (idx : Fin 256) (d : Nat) (leaf : Spec.Bytes), resolvePath m who xs = .ok d (some idx.val) leaf ∧
      uid m who = Spec.owner m idx.val ∧
      Complete r k l root ret 0 (.mode idx) (Mask top pathBuffers (.mode idx)) ∧
      mode (r.state l).cpu.external idx.val = mode ans.2 idx.val
  else Complete r k l root ret ans.1 .none (CallerWrites top)

private theorem noEdit {rv : Word} (w : Window (r.state k).cpu.external (reg (stage r k) 4))
    (pc : Reached r l root ret) (ptr : reg (stage r l) 4 = reg (stage r k) 4 + 8)
    (val : reg (stage r l) 0 = rv) (fl : Flow r k l (CallerWrites (reg (stage r k) 4))) :
    Complete r k l root ret rv .none (CallerWrites (reg (stage r k) 4)) :=
  ⟨pc,ptr,val,fl,preserve (B := pathBuffers) (fl.allow (callerMask w (fun _ a => a)))⟩

theorem sys_chmod_direct (o : Ordinary r) (h : Reached r k root 0x204310)
    (map : Direct.Mapped r k root) (w : Window (r.state k).cpu.external (reg (stage r k) 4))
    (cell : Contains (r.state k).cpu.external (reg (stage r k) 4) ret) (low : ret.toNat < 2^32)
    (data : Data (r.state k).cpu.external) (proc : reg (stage r k) 7 = Roles.procAddr who)
    (arg : reg (stage r k) 6 = src) (pg : CharPages (r.state k).cpu.external who src 256)
    (path : UserPath (r.state k).cpu.external who src xs) (ne : 0 < xs.length)
    (tree : Tree (r.state k).cpu.external) (cur : cwd (r.state k).cpu.external who < 256) :
    ∃ l, ChmodReply r k l root ret who xs (lo (stage r k) 2) := by
  by_cases on : hasFs (r.state k).cpu.external who
  case neg =>
    have off : memLoad (r.state k).cpu.external (Roles.procAddr who + 0x2c4) 32 = 0 := Classical.byContradiction on
    have rd : LowArea (r.state k).cpu.external (fsFlag r k) 4 := by
      unfold fsFlag; rw [proc]; exact procField data who (n := 0x2c4) (by decide)
    have z := sys_chmod_denied o h rfl cell low rd.1 (by unfold fsFlag; rw [proc]; exact off)
    refine ⟨k+4,?_⟩
    dsimp only [ChmodReply,chmodCall]
    simp only [off, ↓reduceIte, show eacces ≠ (0 : Word) by decide]
    exact noEdit w z.result.dest z.result.rsp z.result.rax (z.result.flow.allow (fun _ h => False.elim h))
  obtain ⟨a,z⟩ := caller .chmod o h map w cell data (fun _ => on) proc arg pg path ne tree cur
  let m := (r.state k).cpu.external
  let req := lo (stage r k) 2
  cases eq : resolvePath (r.state k).cpu.external who xs with
  | error e =>
    rw [eq] at z
    obtain ⟨l,d,ptr,val,fl⟩ := errorRet o z low
    refine ⟨l,?_⟩
    dsimp only [ChmodReply,chmodCall]
    unfold hasFs at on
    simp only [on,eq,chmodResult,errCode z.well,↓reduceIte]
    exact noEdit w d ptr val fl
  | ok dir v leaf =>
    rw [eq] at z
    have idx : execTarget (r.state a).cpu.external (reg (stage r a) 5) = target32 v := by
      rw [execTarget,z.bp]; exact z.pub.2.1
    cases v with
    | none =>
      obtain ⟨l,d,ptr,val,fl,_⟩ := chmod_missing o z.dest z.map z.w z.bp z.val idx z.ptr z.cell low
      refine ⟨l,?_⟩
      dsimp only [ChmodReply,chmodCall]
      unfold hasFs at on
      simp only [on,eq,chmodResult,show enoent ≠ (0 : Word) by decide,↓reduceIte]
      exact noEdit w d ptr val (z.flow.trans (fl.allow (fun _ h => False.elim h)))
    | some i =>
      have lt := z.well.2.1 i rfl
      let slot : Fin 256 := ⟨i,lt⟩
      have r3 : reg (stage r a) 3 = Roles.procAddr who := z.r3.trans proc
      obtain ⟨l,d,ptr,val,stored,fl,_⟩ := chmod_resolved o z.dest z.map z.w z.bp z.val z.data
        slot idx z.ptr r3 z.cell low
      have ow : Spec.owner (r.state a).cpu.external slot.val = Spec.owner m i :=
        z.same.node lt 20 32 (by decide)
      have id : uid (r.state a).cpu.external who = uid m who := z.same.proc who 0x2bc (by decide)
      have mo : mode (r.state a).cpu.external slot.val = mode m i := z.same.node lt 16 32 (by decide)
      have r14 : lo (stage r a) 14 = req := congrArg (BitVec.setWidth 32) z.r14
      rw [ow,id] at val stored fl
      have exactSpec := chmod_exact on eq lt req
      refine ⟨l,?_⟩
      dsimp only [ChmodReply]
      by_cases allowed : uid m who = Spec.owner m i
      · have ok := exactSpec.1.mpr allowed
        rw [ite_eq_left ok]
        rw [ite_eq_left allowed.symm] at val
        have full : Flow r k l (Mask (reg (stage r k) 4) pathBuffers (.mode slot)) :=
          (z.flow.allow (callerMask w (fun _ h => h))).trans (fl.allow (fun _ h => .inr (.inr h.2)))
        refine ⟨slot,dir,leaf,eq,allowed,⟨d,ptr,val,full,preserve full⟩,?_⟩
        have write := stored allowed.symm
        rw [mo,r14] at write
        apply write.trans
        rw [chmodBits,BitVec.or_comm,BitVec.and_comm 0xf000]
        exact (exactSpec.2.1 ok).symm
      · have bad := exactSpec.2.2.1 allowed
        have denied : Spec.owner m i ≠ uid m who := Ne.symm allowed
        rw [ite_eq_right denied] at val
        have full := z.flow.trans (fl.allow (fun _ hit => False.elim (denied hit.1)))
        have err : (chmodCall (r.state k).cpu.external who xs (lo (stage r k) 2)).1 = eperm :=
          congrArg Prod.fst bad
        rw [err,ite_eq_right (by decide)]
        exact noEdit w d ptr val full

end End
end RamfsPath
end JobChannel.HTTPS.Agent.Low

namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
namespace RamfsPath
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open Channel
variable {r : KernelRun} {k l : Nat} {root ret sp p q a : Word} {P : Word → Prop}
open Code
namespace End
open Spec Startup Startup.Window Transfer
open _root_.JobChannel.Harness (chunkMax)
variable {s t : View} {m m' : Ram} {i n j : Nat} {x y buf hub : Word}
variable {xs : Spec.Bytes} {src dst : Word} {who : Fin 16} {c : Caller} {live : Present}
variable {v : View}
private theorem stillArea (z : Segment r k l root P v)
    (h : LowArea (r.state k).cpu.external a n) : LowArea v.ram a n := by
  refine ⟨⟨h.1.lo,h.1.hi,?_⟩,h.2⟩
  intro j hj
  have := h.2
  have low : Protected (a + BitVec.ofNat 64 j) := .inl (by rw [h.1.addr hj]; omega)
  rw [←z.model.mem _ low]
  exact z.flow.live _ low (h.1.live j hj)

private theorem readInodeField (z : Segment r k l root (StackPart sp) v)
    (h : InodeField (r.state k).cpu.external a n) : Readable v a n :=
  areaRead (stillArea z ⟨h.bytes,by have := h.endAddr; omega⟩) rfl

private theorem readInodeValue (z : Segment r k l root (StackPart sp) v)
    (bits : Nat) (h : InodeField (r.state k).cpu.external a (bits/8)) :
    memLoad v.ram a bits = memLoad (r.state k).cpu.external a bits := by
  apply memLoad_eq_of_bytes
  intro j hj
  have lim := h.endAddr
  have eq := h.bytes.addr hj
  have hx : Protected (a + BitVec.ofNat 64 j) := .inl (by omega)
  rw [←z.model.mem _ hx]
  apply z.flow.frame _ hx
  intro hit
  have := hit.1
  omega

private theorem writeFrame (z : Segment r k l root (StackPart sp) v)
    (h : FrameField (r.state k).cpu.external a n sp) : WritableBytes v a n (locked (StackPart sp)) := by
  have := h.hi
  have := h.top
  apply areaWrite (stillArea z ⟨h.bytes,by omega⟩) rfl
  intro j hj
  unfold StackPart
  rw [h.bytes.addr hj]
  have := h.lo
  omega

private theorem statFillPtr (o : Ordinary r) (h : Reached r k root 0x20429b)
    (map : Direct.Mapped r k root)
    (u : StatAreas (r.state k).cpu.external (reg (stage r k) 0) (reg (stage r k) 5)) :
    ∃ l, StatReady r k l root ∧ reg (stage r l) 4 = reg (stage r k) 4 := by
  let m := (r.state k).cpu.external
  let off := reg (stage r k) 0
  let bp := reg (stage r k) 5
  let mode := memLoad m (off + 0x222af0) 32
  let uid := memLoad m (off + 0x222af4) 32
  let ino := memLoad m (off + 0x222ae0) 64
  let dev := memStore m (bp + 0xffffffffffffffc8) (1#64)
  let ids := memStore dev (bp + 0xffffffffffffffd0) (memLoad dev (off + 0x222ae0) 64)
  let tag := memLoad ids (off + 0x222af0) 32
  let md := memStore ids (bp + 0xffffffffffffffd8) ((tag.setWidth 64).setWidth 32)
  let user := memLoad md (off + 0x222af4) 32
  let fields := memStore md (bp + 0xffffffffffffffdc) ((user.setWidth 64).setWidth 32)
  have a := beginSegment (StackPart bp) h map
  have b := a.next o i20429b rfl (writeFrame a u.devSlot)
  have c := b.next o i2042a3 rfl (readInodeField b u.number)
  have d := c.next o i2042aa rfl (writeFrame c u.inoSlot)
  have e := d.next o i2042ae rfl (readInodeField d u.mode)
  have f := e.next o i2042b4 rfl (writeFrame e u.modeSlot)
  have g := f.next o i2042b7 rfl (readInodeField f u.uid)
  have w := g.next o i2042bd rfl (writeFrame g u.uidSlot)
  have t := w.next o i2042c0 rfl trivial
  have t1 := t.next o i2042c6 rfl trivial
  have t2 := t1.next o i2042cc rfl rfl
  have inoEq : memLoad dev (off + 0x222ae0) 64 = ino := readInodeValue b 64 u.number
  have modeEq : tag = mode := readInodeValue d 32 u.mode
  have userEq : user = uid := readInodeValue f 32 u.uid
  have test : condHolds 4 (cmpSpec (((((tag.setWidth 64).setWidth 32) &&& 0xf000#32).setWidth 64).setWidth 32)
      0x4000#32) = decide (mode &&& 0xf000#32 = 0x4000#32) := by
    rw [lo_of_setWidth64,lo_of_setWidth64,modeEq,condHolds_4,cmpSpec_ZF,Bool.eq_iff_iff,
      beq_iff_eq,decide_eq_true_eq]
  let size := if mode &&& 0xf000#32 = 0x4000#32 then 0 else memLoad m (off + 0x222ae8) 64
  have endImage : memStore fields (bp + 0xffffffffffffffe0) size = statImage m off bp := by
    unfold fields
    rw [userEq,lo_of_setWidth64]
    unfold md
    rw [modeEq,lo_of_setWidth64]
    unfold ids
    rw [inoEq]
    rfl
  have finish {l : Nat} {s : View} (z : Segment r k l root (StackPart bp) s)
      (pc : s.pc = 0x2042ea) (mem : s.ram = fields) (sz : s.g 0 = size)
      (base : s.g 5 = bp) (src : s.g 14 = reg (stage r k) 14) (dst : s.g 3 = reg (stage r k) 3)
      (rsp : s.g 4 = reg (stage r k) 4) :
      StatReady r k (l+5) root ∧ reg (stage r (l+5)) 4 = reg (stage r k) 4 := by
    have z1 := z.next o i2042ea pc trivial
    have z2 := z1.next o i2042ed rfl (by
      change WritableBytes _ (s.g 5 + 0xffffffffffffffe0) 8 _
      rw [base]
      exact writeFrame z1 u.sizeSlot)
    have z3 := z2.next o i2042f1 rfl trivial
    have z4 := z3.next o i2042f5 rfl trivial
    have z5 := z4.next o i2042fa rfl trivial
    refine ⟨⟨z5.reach,(z5.model.regs 7).trans src,(z5.model.regs 6).trans dst,
      (z5.model.regs 2).trans (congrArg (· + 0xffffffffffffffc8) base),z5.model.regs 1,z5.flow,?_⟩,(z5.model.regs 4).trans rsp⟩
    intro x hx
    apply (z5.model.mem _ hx).trans
    change (memStore s.ram (s.g 5 + 0xffffffffffffffe0) (s.g 0))[x]? = _
    rw [mem,base,sz,endImage]
  by_cases dir : mode &&& 0xf000#32 = 0x4000#32
  · have z := t2.next o i2042ce (by
      apply (congrArg (fun b : Bool => if !b then (0x2042e3 : Word) else 0x2042ce) test).trans
      rw [decide_eq_true dir]; rfl) trivial
    have z1 := z.next o i2042d0 rfl trivial
    exact ⟨_,finish z1 rfl (by kernel_rfl) (by
      change ((off.setWidth 32) ^^^ (off.setWidth 32)).setWidth 64 = size
      simp [size,dir]) rfl rfl rfl rfl⟩
  · have z := t2.next o i2042e3 (by
      apply (congrArg (fun b : Bool => if !b then (0x2042e3 : Word) else 0x2042ce) test).trans
      rw [decide_eq_false dir]; rfl) (readInodeField t2 u.size)
    exact ⟨_,finish z rfl (by kernel_rfl) ((readInodeValue t2 64 u.size).trans (ite_eq_right dir).symm)
      rfl rfl rfl rfl⟩

private theorem targetBacked (w : Window m sp) (bp : x = sp - 8) :
    LowArea m (x + 0xffffffffffffffec) 4 := by
  have l := w.lo
  have h := w.hi
  have eq : x + 0xffffffffffffffec = sp - 28 := by
    rw [bp,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]
    rfl
  have val : (x + 0xffffffffffffffec).toNat = sp.toNat - 28 := by
    rw [eq,sub_word_toNat (by change 28 ≤ sp.toNat; omega)]; rfl
  exact w.stack.area (by omega) (by omega) (by omega) (by omega)
private theorem widePresent {idx : Dword} (lt : i < 256) (e : idx = BitVec.ofNat 32 i) :
    idx.setWidth 64 ≠ (0xffffffff#32).setWidth 64 := by
  rw [e]
  intro h
  have := congrArg (BitVec.setWidth 32) h
  rw [lo_of_setWidth64,lo_of_setWidth64] at this
  exact active32 lt this

private theorem statBuilt (o : Ordinary r) (h : Reached r k root 0x204282)
    (map : Direct.Mapped r k root) (w : Window (r.state k).cpu.external sp)
    (bp : reg (stage r k) 5 = sp-8) (zero : reg (stage r k) 0 = 0)
    (data : Data (r.state k).cpu.external) (idx : Fin 256)
    (target : execTarget (r.state k).cpu.external (reg (stage r k) 5) = BitVec.ofNat 32 idx.val) :
    ∃ l, StatReady r (k+7) l root ∧
      reg (stage r (k+7)) 0 = inodeOffset (BitVec.ofNat 32 idx.val) ∧
      reg (stage r (k+7)) 5 = reg (stage r k) 5 ∧
      reg (stage r (k+7)) 14 = reg (stage r k) 14 ∧
      reg (stage r (k+7)) 3 = reg (stage r k) 3 ∧
      Flow r k (k+7) (fun _ => False) ∧ reg (stage r l) 4 = reg (stage r k) 4 := by
  let v := reg (stage r k) 0
  have branch : (if !((v &&& v) == 0) then 0x204302 else 0x204287) = (0x204287 : Word) := by unfold v; rw [zero]; rfl
  have a := beginSegment (fun _ => False) h map
  have b := a.next o i204282 rfl trivial
  have u := b.next o i204285 rfl rfl
  have t := u.next o i204287 branch (areaRead (targetBacked w bp) rfl)
  have e := t.next o i20428a rfl trivial
  have f := e.next o i20428f rfl trivial
  have g := f.next o i204292 rfl rfl
  have z := g.next o i204294 (nextByNe (widePresent idx.isLt target)) trivial
  have off : reg (stage r (k+7)) 0 = inodeOffset (BitVec.ofNat 32 idx.val) :=
    (z.model.regs 0).trans (congrArg inodeOffset target)
  have basePtr : reg (stage r (k+7)) 5 = reg (stage r k) 5 := z.model.regs 5
  have r3 : reg (stage r (k+7)) 3 = reg (stage r k) 3 := z.model.regs 3
  have r14 : reg (stage r (k+7)) 14 = reg (stage r k) 14 := z.model.regs 14

  have a' := stat_areas (data.move z.flow) (w.move z.flow) (basePtr.trans bp) idx.isLt
  rw [← off] at a'
  obtain ⟨l,y,rsp⟩ := statFillPtr o z.reach z.map a'
  exact ⟨_,y,off,basePtr,r14,r3,z.flow,rsp.trans (z.model.regs 4)⟩
private theorem preserveRow (h : Flow r k l P) (off : ∀ x, P x → 0x20d210 ≤ x.toNat)
    (row : BulkRow who (r.state k).cpu.external) :
    BulkRow who (r.state l).cpu.external := by
  have keep (x : Word) (hx : x.toNat < 0x20d210) :
      (r.state l).cpu.external[x]? = (r.state k).cpu.external[x]? :=
    h.frame x (.inl (by omega)) (fun hit => Nat.not_lt_of_ge (off x hit) hx)
  have size := row.sizeWord.keep keep
  exact ⟨row.toRow.preserveLow keep, size.size, size.read⟩

def CopyPlan (m : Ram) (who : Fin 16) (buf : Word) (n : Nat) : Bool → Prop
  | true => ∃ live, BulkRow who m ∧ Sparse (homeOf who) live m ∧
      Span live buf.toNat n ∧ Resident m who buf n
  | false => InvalidUserSpan m who buf n true

variable {ok : Bool}

private theorem CopyPlan.move (h : CopyPlan (r.state k).cpu.external who buf n ok)
    (pos : 0 < n) (fl : Flow r k l P)
    (bd : ∀ x, P x → 0x20d210 ≤ x.toNat ∧ x.toNat < 0x1600000) :
    CopyPlan (r.state l).cpu.external who buf n ok := by
  have eq : Held r k l := by
    refine ⟨?_,fl.fixed⟩
    intro x remote
    exact fl.frame _ (.inr remote) (fun hit => by
      have := (bd x hit).2
      unfold remoteByte at remote; omega)
  cases ok with
  | false =>
    exact InvalidUserSpan.preserve h pos (fun x lo =>
      fl.frame x (.inl (by omega)) (fun hit => by have := (bd x hit).1; omega)) eq.ram
  | true =>
    obtain ⟨live,words,sparse,span,res⟩ := h
    exact ⟨live,preserveRow fl (fun _ a => (bd _ a).1) words,keptTables eq.ram sparse,
      span,res.move span eq.ram⟩

private theorem byteEq (eq : m'[x]? = m[y]?) : memLoad m' x 8 = memLoad m y 8 := by
  rw [memLoad_8,memLoad_8]
  exact congrArg (fun b : Option UInt8 => (b.getD 0).toBitVec) eq

private theorem leLen {bits : Nat} (v : BitVec bits) : (leBytes v).length = bits / 8 := by
  simp [leBytes]

private theorem imageAdd {bits : Nat} (v : BitVec bits)
    (img : ImageAt m (linear a) xs) (bd : xs.length + bits/8 ≤ 2^64) :
    ImageAt (memStore m (a + num xs.length) v) (linear a) (xs ++ leBytes v) := by
  intro j hj
  rw [List.length_append,leLen] at hj
  have shift (t : Nat) : a + num xs.length + num t = linear a (xs.length + t) := by
    rw [BitVec.add_assoc,linear,num,num,num,BitVec.ofNat_add]
  by_cases lt : j < xs.length
  · apply Eq.trans _ (show memLoad m (linear a j) 8 = _ by
      rw [img j lt,keyByte,keyByte,List.getElem?_append_left lt])
    apply byteEq
    apply memStore_getElem?_of_ne
    intro t ht eq
    change a + num xs.length + num t = linear a j at eq
    rw [shift] at eq
    have := add_ofNat_inj a (show xs.length + t < 2^64 by omega) (show j < 2^64 by omega) eq.symm
    omega
  · let t := j - xs.length
    have ht : t < bits/8 := by unfold t; omega
    have addr : linear a j = a + num xs.length + num t := by rw [shift]; congr 1; unfold t; omega
    rw [addr,memLoad_8]
    change (((memStore m (a + num xs.length) v)[a + num xs.length + BitVec.ofNat 64 t]?).getD 0).toBitVec = _
    rw [memStore_getElem?_self_of_le _ _ v (by omega) t ht,
      keyByte,List.getElem?_append_right (by omega)]
    simp only [leBytes,List.getElem?_map,List.getElem?_range,show j - xs.length < bits/8 from ht,
      Option.map_some,Option.getD_some]
    apply BitVec.eq_of_toNat_eq
    simp [storedByte,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,t]

private theorem copyOut
    (o : Ordinary r) (a : AtCall r k root 0x205b90 ret sp (Roles.procAddr who) buf hub (num n))
    (low : ret.toNat < 2^32) (room : Space (r.state k).cpu.external sp 11)
    (map : Direct.Mapped r k root) (plan : CopyPlan (r.state k).cpu.external who buf n ok)
    (pos : 0 < n) (cap : n ≤ chunkMax)
    (area : LowArea (r.state k).cpu.external hub n)
    (lo : 0x629300 ≤ hub.toNat) (sep : sp.toNat ≤ hub.toNat ∨ hub.toNat+n ≤ 0x1200000)
    (len : xs.length = n) (image : ImageAt (r.state k).cpu.external (linear hub) xs) :
    ∃ l, Pipes.Back r k l root ret sp ∧ Direct.Mapped r l root ∧
      reg (stage r l) 0 = (if ok then 0 else eft) ∧
      Flow r k l (fun x => StackPart sp x ∨
        (ok = true ∧ UserByte x ∧ Direct.Seen (userByte who buf) n x)) ∧
      (ok = true → ImageAt (r.state l).cpu.external (userByte who buf) xs) := by
  have hi := area.2
  have high := a.cell.hi
  have addr (i : Nat) (lt : i < n) : (linear hub i).toNat = hub.toNat+i := area.1.addr lt
  cases ok with
  | false =>
    obtain ⟨back,rv,fl⟩ := copyToUserFault (hub := hub) o a low room pos cap plan
    refine ⟨_,back,fl.mapped map ?_,rv,fl.allow (fun _ h => .inl h),by intro bad; contradiction⟩
    intro x t h
    have l : 0x1a00000 ≤ x.toNat := t.1
    have := h.2
    omega
  | true =>
    obtain ⟨live,words,sparse,span,res⟩ := plan
    have batch : Direct.QueryBatch (r.state k).cpu.external (linear hub) (userByte who buf) n := by
      refine ⟨⟨?_,area.1.live,?_⟩,user_range who span res,?_,fun _ i _ j => userByte_inj who span i j⟩
      · intro i lt
        unfold Direct.QuerySource
        rw [addr i lt]; omega
      · intro i lt
        rw [Direct.virtualAt,ite_eq_left (by rw [addr 0 pos]; omega),Direct.virtualAt,
          ite_eq_left (by rw [addr i lt]; omega),show linear hub 0 = hub from BitVec.add_zero _]
        rfl
      · intro i lt j ht e
        have := userByte_bounds who span ht
        have eq := addr i lt
        rw [e] at eq; omega
    have start : Begins true (userAt (homeOf who) buf) hub (linear hub) (userByte who buf) := by
      constructor
      · rw [show linear hub 0 = hub from BitVec.add_zero _,Direct.virtualAt,ite_eq_left (by omega)]
        rfl
      · simp [userByte_zero]
    obtain ⟨back,rv,mv⟩ := queryProcedure (d := true) (hub := hub) o a low room map words
      sparse span pos cap batch (fun i lt => by rw [addr i lt]; omega) start
    refine ⟨_,back,queryKeepMap mv batch (by omega) map,rv,mv.flow.allow ?_,?_⟩
    · rintro x (st|⟨i,lt,rfl⟩)
      · exact .inl st
      exact .inr ⟨rfl,userByte_bounds who span lt,i,lt,rfl⟩
    · intro _ i lt
      exact (byteEq (mv.copied i (by omega))).trans (image i lt)

private theorem statImageCorrect (eq : SameTables m m') (lt : i < 256) (bp : Word) :
    ImageAt (statImage m' (inodeOffset (BitVec.ofNat 32 i)) bp)
      (linear (bp + 0xffffffffffffffc8)) (statBytes m i) := by
  let a := bp + 0xffffffffffffffc8
  have first : ImageAt m' (linear a) [] := fun _ h => by simp at h
  have dev := imageAdd (1#64) first (by decide)
  have ids := imageAdd (ino m i) dev (by simp only [List.length_append,leLen]; decide)
  have md := imageAdd (mode m i) ids (by simp only [List.length_append,leLen]; decide)
  have own := imageAdd (Spec.owner m i) md (by simp only [List.length_append,leLen]; decide)
  have last := imageAdd (if mode m i &&& 0xf000 = 0x4000 then (0 : Word) else Spec.size m i)
    own (by simp only [List.length_append,leLen]; decide)
  have e0 : inodeOffset (BitVec.ofNat 32 i) + 0x222ae0 = base i := slotAddr lt (slotWord32 lt)
  have e8 : inodeOffset (BitVec.ofNat 32 i) + 0x222ae8 = base i + 8 := fieldEq lt 8
  have e16 : inodeOffset (BitVec.ofNat 32 i) + 0x222af0 = base i + 16 := fieldEq lt 16
  have e20 : inodeOffset (BitVec.ofNat 32 i) + 0x222af4 = base i + 20 := fieldEq lt 20
  have numEq : memLoad m' (base i) 64 = ino m i := by
    have := eq.node lt 0 64 (by decide)
    rw [show base i + num 0 = base i from BitVec.add_zero _] at this
    exact this
  have sizeEq : memLoad m' (base i + 8) 64 = Spec.size m i := eq.node lt 8 64 (by decide)
  have modeEq : memLoad m' (base i + 16) 32 = mode m i := eq.node lt 16 32 (by decide)
  have uidEq : memLoad m' (base i + 20) 32 = Spec.owner m i := eq.node lt 20 32 (by decide)
  unfold statImage
  rw [e0,e8,e16,e20,numEq,sizeEq,modeEq,uidEq]
  simp only [List.nil_append,List.length_append,leLen,a,BitVec.add_assoc] at last
  exact last

private theorem boundedWrites (w : Window m sp) (x : Word) (h : CallerWrites sp x) :
    0x20d210 ≤ x.toNat ∧ x.toNat < 0x1600000 := by
  have := w.hi
  have := outside w x h
  omega

private theorem callerMap (w : Window (r.state k).cpu.external sp)
    (map : Direct.Mapped r k root) (fl : Flow r k l (CallerWrites sp)) :
    Direct.Mapped r l root := by
  apply fl.mapped map
  intro x t hit
  have h : 0x1a00000 ≤ x.toNat := t.1
  have := boundedWrites w x hit
  omega

def SentWrites (sp : Word) (who : Fin 16) (buf : Word) (n : Nat) (ok : Bool) (x : Word) :=
  CallerWrites sp x ∨ (ok = true ∧ UserByte x ∧ Direct.Seen (userByte who buf) n x)

private theorem sentMask (w : Window m sp) (x : Word) (h : SentWrites sp who buf n ok x) :
    Mask sp (fun y => pathBuffers y ∨ (ok = true ∧ UserByte y ∧ Direct.Seen (userByte who buf) n y)) .none x := by
  rcases h with h|h
  · exact callerMask w (fun _ a => .inl a) x h
  have := h.2.1.1
  exact .inr (.inl ⟨by omega,.inr h⟩)

private theorem sentTop (w : Window (r.state k).cpu.external sp)
    (cell : Contains (r.state k).cpu.external sp ret)
    (fl : Flow r k l (SentWrites sp who buf n ok)) : memLoad (r.state l).cpu.external sp 64 = ret := by
  have := w.hi
  have := w.lo
  apply Eq.trans _ cell.value
  apply memLoad_eq_of_bytes
  intro i lt
  have := Pipes.small_add (a := sp) (i := i) (by omega)
  apply fl.frame _ (.inl (by omega))
  rintro (h|h)
  · have := outside w _ h; omega
  have := h.2.1.1
  omega

private theorem sendAt {depth : Nat} (o : Ordinary r)
    (w : Window (r.state k).cpu.external sp) (map : Direct.Mapped r k root)
    (dp : 8 ≤ depth ∧ depth ≤ 184)
    (pushed : Pushed r k root 0x205b90 (sp-num depth) ret)
    (low : ret.toNat < 2^32) (proc : reg (stage r k) 7 = Roles.procAddr who)
    (dst : reg (stage r k) 6 = buf) (src : reg (stage r k) 2 = hub)
    (cnt : reg (stage r k) 1 = num n)
    (plan : CopyPlan (r.state k).cpu.external who buf n ok) (pos : 0 < n) (cap : n ≤ chunkMax)
    (area : LowArea (r.state k).cpu.external hub n) (lo : 0x629300 ≤ hub.toNat)
    (sep : (sp-num depth).toNat+8 ≤ hub.toNat ∨ hub.toNat+n ≤ 0x1200000)
    (len : xs.length = n) (image : ImageAt (r.state k).cpu.external (linear hub) xs) :
    ∃ l, Pipes.Back r (k+1) l root ret (sp-num depth) ∧ Direct.Mapped r l root ∧
      reg (stage r l) 0 = (if ok then 0 else eft) ∧
      Flow r k l (SentWrites sp who buf n ok) ∧
      (ok = true → ImageAt (r.state l).cpu.external (userByte who buf) xs) := by
  have h := w.hi
  have b := w.lo
  have numEq := num_small (i := depth) (by omega)
  have loc : (sp-num depth).toNat = sp.toNat-depth := by
    rw [sub_word_toNat (by omega),numEq]
  have fl := Flow.push (z := sp) pushed (by omega)
  have a : AtCall r (k+1) root 0x205b90 ret (sp-num depth) (Roles.procAddr who) buf hub (num n) :=
    ⟨pushed.dest,pushed.ptr,fl.cell (w.cell (by omega) (by omega)),pushed.top,
      (pushed.regs 7 (by decide)).trans proc,(pushed.regs 6 (by decide)).trans dst,
      (pushed.regs 2 (by decide)).trans src,(pushed.regs 1 (by decide)).trans cnt⟩
  have next := callerMap w map (fl.allow (fun _ h => .inl h))
  have pp := plan.move pos fl (fun _ h => boundedWrites w _ (.inl h))
  have img : ImageAt (r.state (k+1)).cpu.external (linear hub) xs := by
    intro i lt
    have hx : (linear hub i).toNat = hub.toNat + i := area.1.addr (by omega)
    have := area.2
    apply Eq.trans _ (image i lt)
    apply byteEq
    rw [pushed.store _ (by omega)]
    apply memStore_getElem?_of_ne
    intro j hj eq
    have := Pipes.small_add (a := sp-num depth) (i := j) (by omega)
    rw [eq] at this
    have hl : (sp-num depth).toNat ≥ 0x1200000 := by omega
    omega
  obtain ⟨l,back,mp,rv,move,after⟩ := copyOut o a low ((w.move fl).space (by omega) (by omega))
    next pp pos cap (lowMove area fl) lo (by omega) len img
  refine ⟨l,back,mp,rv,(fl.allow (fun _ h => .inl (.inl h))).trans (move.allow ?_),after⟩
  rintro x (s|hit)
  · exact .inl (.inl ⟨s.1,by have := s.2; omega⟩)
  exact .inr hit

private theorem keepImage {addr : Spec.Destination} (fl : Flow r k l (fun _ => False))
    (hi : ∀ j < xs.length, Protected (addr j)) (h : ImageAt (r.state k).cpu.external addr xs) :
    ImageAt (r.state l).cpu.external addr xs := by
  intro j lt
  exact (byteEq (fl.frame _ (hi j lt) (fun a => a))).trans (h j lt)

private theorem CopyPlan.bounds (plan : CopyPlan m who buf n ok) (yes : ok = true)
    (j : Nat) (lt : j < n) : Protected (userByte who buf j) := by
  subst ok
  obtain ⟨live,_,_,span,_⟩ := plan
  exact .inr (.inr (userByte_bounds who span lt).1)

private theorem statFound {d : Nat} {leaf : Spec.Bytes}
    (o : Ordinary r) (w : Window (r.state k).cpu.external (reg (stage r k) 4))
    (cell : Contains (r.state k).cpu.external (reg (stage r k) 4) ret)
    (low : ret.toNat < 2^32) (proc : reg (stage r k) 7 = Roles.procAddr who)
    (dest : reg (stage r k) 2 = buf)
    (z : Returned r k l root ret .stat (.ok d (some i) leaf))
    (plan : CopyPlan (r.state k).cpu.external who buf 32 ok) :
    ∃ j, Complete r k j root ret (if ok then 0 else eft) .none
        (SentWrites (reg (stage r k) 4) who buf 32 ok) ∧
      (ok = true → ImageAt (r.state j).cpu.external (userByte who buf) (statBytes (r.state k).cpu.external i)) := by
  have lo : 0x1200000+280 ≤ (reg (stage r k) 4).toNat := w.lo
  have hi : (reg (stage r k) 4).toNat + 8 ≤ 0x1600000 := w.hi
  have lt := z.well.2.1 i rfl
  have idx : execTarget (r.state l).cpu.external (reg (stage r l) 5) = BitVec.ofNat 32 i := by
    rw [execTarget,z.bp]; exact z.pub.2.1
  obtain ⟨a,u,off,bp,r14,r3,f,rsp⟩ := statBuilt o z.dest z.map z.w z.bp z.val z.data ⟨i,lt⟩ idx
  have same : SameTables (r.state k).cpu.external (r.state (l+7)).cpu.external := by
    intro x h
    have := h.2
    exact (f.frame x (.inl (by omega)) id).trans (z.same x h)
  have b : reg (stage r (l+7)) 5 = (reg (stage r k) 4)-8 := bp.trans z.bp
  have p : ((reg (stage r k) 4)-8).toNat = (reg (stage r k) 4).toNat-8 := sub8_toNat (by omega)
  have partialFlow : Flow r k a (CallerWrites (reg (stage r k) 4)) := by
    refine (z.flow.trans (f.allow (fun _ h => False.elim h))).trans (u.frame.allow ?_)
    intro x h
    rw [b] at h
    exact .inl ⟨h.1,by have := h.2; omega⟩
  let hub := reg (stage r (l+7)) 5 + 0xffffffffffffffc8
  have hubEq : hub = (reg (stage r k) 4)-64 := by
    unfold hub
    rw [b,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]
    rfl
  have hubNat : hub.toNat = (reg (stage r k) 4).toNat-64 := by
    rw [hubEq,sub_word_toNat (by change 64 ≤ (reg (stage r k) 4).toNat; omega)]
    rfl
  have img : ImageAt (r.state a).cpu.external (linear hub) (statBytes (r.state k).cpu.external i) := by
    intro j h
    have bound : j < 32 := by rw [stat_size] at h; exact h
    have addr : (linear hub j).toNat = hub.toNat+j := displaced hub j (by omega)
    have e := u.bytes (linear hub j) (.inl (by omega))
    rw [off] at e
    exact (byteEq e).trans (statImageCorrect same lt _ j h)
  have st : ((reg (stage r k) 4)-num 80).toNat = (reg (stage r k) 4).toNat-80 := by
    rw [sub_word_toNat (by change 80 ≤ (reg (stage r k) 4).toNat; omega)]
    rfl
  have wa := w.move partialFlow
  have psh : Pushed r a root 0x205b90 ((reg (stage r k) 4)-num 80) 0x204302 :=
    call o u.callSite (by rw [rsp,z.ptr,BitVec.add_sub_cancel]; rfl) (wa.cell (by omega) (by omega))
      0x188e b2042fd (by decide)
  have pp := plan.move (by decide) partialFlow (boundedWrites w)
  have mp := callerMap z.w z.map ((f.allow (Q := CallerWrites (reg (stage r k) 4)) (fun _ h => False.elim h)).trans
    (u.frame.allow (fun _ h => .inl ⟨h.1,by have hh := h.2; rw [b] at hh; omega⟩)))
  obtain ⟨c,back,next,rv,mv,after⟩ := sendAt (n := 32) (hub := hub) o wa mp (by decide : 8 ≤ 80 ∧ 80 ≤ 184)
    psh (by decide) (u.proc.trans (r14.trans (z.r14.trans proc)))
    (u.toUser.trans (r3.trans (z.r3.trans dest))) u.buffer u.size pp (by decide) (by decide)
    (wa.stack.area (by omega) (by omega) (by omega) (by omega))
    (by omega) (by omega) (stat_size _ _) img
  have total := (partialFlow.allow (fun _ h => Or.inl h)).trans mv
  obtain ⟨j,pc,ptr,val,fl⟩ := outerRet .stat o back.dest next (w.move total) back.ptr
    (sentTop w cell total) low
  have full := total.trans (fl.allow (fun _ h => False.elim h))
  refine ⟨j,⟨pc,ptr,val.trans rv,full,preserve (full.allow (sentMask w))⟩,?_⟩
  intro yes
  exact keepImage fl (fun j lt => plan.bounds yes j (by rw [stat_size] at lt; exact lt)) (after yes)

def StatReply (r : KernelRun) (k l : Nat) (root ret : Word) (who : Fin 16)
    (xs : Spec.Bytes) (buf : Word) (ok : Bool) :=
  let m := (r.state k).cpu.external
  let rv := (statCall m who xs (userByte who buf) ok).1
  Complete r k l root ret rv .none (SentWrites (reg (stage r k) 4) who buf 32 ok) ∧
  (rv = 0 → ∃ d i leaf, resolvePath m who xs = .ok d (some i) leaf ∧
    ImageAt (r.state l).cpu.external (userByte who buf) (statBytes m i))

theorem sys_stat_direct (o : Ordinary r) (h : Reached r k root 0x204250)
    (map : Direct.Mapped r k root) (w : Window (r.state k).cpu.external (reg (stage r k) 4))
    (cell : Contains (r.state k).cpu.external (reg (stage r k) 4) ret) (low : ret.toNat < 2^32)
    (data : Data (r.state k).cpu.external) (proc : reg (stage r k) 7 = Roles.procAddr who)
    (arg : reg (stage r k) 6 = src) (pg : CharPages (r.state k).cpu.external who src 256)
    (path : UserPath (r.state k).cpu.external who src xs) (ne : 0 < xs.length)
    (tree : Tree (r.state k).cpu.external) (cur : cwd (r.state k).cpu.external who < 256)
    (out : reg (stage r k) 2 = buf)
    (plan : CopyPlan (r.state k).cpu.external who buf 32 ok) :
    ∃ l, StatReply r k l root ret who xs buf ok := by
  have fail {l : Nat} {e : Word} (nz : e ≠ 0)
      (ans : (statCall (r.state k).cpu.external who xs (userByte who buf) ok).1 = e)
      (pc : Reached r l root ret) (ptr : reg (stage r l) 4 = reg (stage r k) 4 + 8)
      (val : reg (stage r l) 0 = e) (fl : Flow r k l (CallerWrites (reg (stage r k) 4))) :
      ∃ l, StatReply r k l root ret who xs buf ok := by
    refine ⟨l,?_⟩
    dsimp only [StatReply]
    rw [ans]
    exact ⟨⟨pc,ptr,val,fl.allow (fun _ h => .inl h),(noEdit w pc ptr val fl).preserved⟩,
      fun e => False.elim (nz e)⟩
  by_cases on : hasFs (r.state k).cpu.external who
  case neg =>
    have off : memLoad (r.state k).cpu.external (Roles.procAddr who + 0x2c4) 32 = 0 := Classical.byContradiction on
    have rd : LowArea (r.state k).cpu.external (fsFlag r k) 4 := by
      unfold fsFlag; rw [proc]; exact procField data who (n := 0x2c4) (by decide)
    have z := sys_stat_denied o h rfl cell low rd.1 (by unfold fsFlag; rw [proc]; exact off)
    exact fail (e := eacces) (by decide) (by rw [statCall,ite_eq_left off]) z.result.dest
      z.result.rsp z.result.rax (z.result.flow.allow (fun _ h => False.elim h))
  obtain ⟨a,z⟩ := caller .stat o h map w cell data (fun _ => on) proc arg pg path ne tree cur
  cases eq : resolvePath (r.state k).cpu.external who xs with
  | error e =>
    rw [eq] at z
    obtain ⟨l,d,ptr,val,fl⟩ := errorRet o z low
    exact fail (errCode z.well) (by rw [statCall,ite_eq_right on,eq]; rfl) d ptr val fl
  | ok dir v leaf =>
    rw [eq] at z
    cases v with
    | none =>
      have idx : execTarget (r.state a).cpu.external (reg (stage r a) 5) = 0xffffffff#32 := by
        rw [execTarget,z.bp]; exact z.pub.2.1
      obtain ⟨l,d,ptr,val,fl,_⟩ := stat_missing o z.dest z.map z.w z.bp z.val idx z.ptr z.cell low
      exact fail (e := enoent) (by decide) (by rw [statCall,ite_eq_right on,eq]; rfl)
        d ptr val (z.flow.trans (fl.allow (fun _ h => False.elim h)))
    | some i =>
      obtain ⟨j,u,img⟩ := statFound o w cell low proc out z plan
      refine ⟨j,?_⟩
      dsimp only [StatReply]
      rw [statCall,ite_eq_right on,eq,statResult]
      cases ok with
      | true => exact ⟨u,fun _ => ⟨dir,i,leaf,rfl,img rfl⟩⟩
      | false => exact ⟨u,fun e => False.elim ((by decide : eft ≠ 0) e)⟩

private def Clean (xs : Spec.Bytes) := ∀ i < xs.length, keyByte xs i ≠ 0

private theorem cleanParts {xs part : Spec.Bytes} (h : Clean xs) (hp : part ∈ components xs) :
    part ≠ [] ∧ Clean part := by
  cases hx : xs with
  | nil => simp [hx,components] at hp
  | cons b bs =>
    rw [hx] at h hp
    by_cases e : b = 0x2f
    · subst b
      rw [compSlash] at hp
      exact cleanParts (xs := bs) (fun i lt => h (i+1) (by simp; omega)) hp
    obtain ⟨p,q,eq,miss,stop⟩ := cut (b::bs)
    have pos : p ≠ [] := by
      intro bad
      subst p
      rw [List.nil_append] at eq
      subst q
      rcases stop with eq|⟨u,eq⟩
      · contradiction
      exact e (List.cons.inj eq).1
    rw [eq,compCut pos miss stop,List.mem_cons] at hp
    have len := congrArg List.length eq
    rw [List.length_cons,List.length_append] at len
    rw [eq] at h
    rcases hp with rfl|hp
    · refine ⟨pos,?_⟩
      intro i lt
      have a := h i (by rw [List.length_append]; omega)
      rw [keyByte,List.getElem?_append_left lt] at a
      exact a
    · apply cleanParts (xs := q) _ hp
      intro i lt
      have a := h (p.length+i) (by rw [List.length_append]; omega)
      rw [keyByte,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at a
      exact a
termination_by xs.length
decreasing_by
  · rw [hx,List.length_cons]; omega
  · have := List.length_pos_iff.mpr pos
    rw [hx,eq,List.length_append]; omega

private theorem absentPart {dir d : Nat} {ps : List Spec.Bytes} {leaf : Spec.Bytes}
    (eq : Spec.walk m who dir ps = .ok d none leaf) : leaf ∈ ps := by
  induction ps generalizing dir with
  | nil => simp [Spec.walk,Spec.self] at eq
  | cons b bs ih =>
    rw [Spec.walk] at eq
    split at eq
    · contradiction
    split at eq
    · contradiction
    split at eq
    · simp only [finishLeaf,Spec.self] at eq
      split at eq
      · simp at eq
      split at eq
      · simp at eq
      exact List.mem_cons.mpr (.inl (Resolution.ok.inj eq).2.2.symm)
    split at eq
    · contradiction
    exact .tail _ (ih eq)

private theorem freshLeaf {d : Nat} {leaf : Spec.Bytes} (h : Clean xs)
    (eq : resolvePath m who xs = .ok d none leaf) : leaf ≠ [] ∧ Clean leaf := by
  unfold resolvePath at eq
  split at eq
  · contradiction
  split at eq
  · contradiction
  exact cleanParts h (absentPart eq)

private theorem copyPrefix {b : Byte} (lt : j < xs.length)
    (old : ∀ i < j, atByte m a i = keyByte xs i) (eq : b = keyByte xs j)
    (small : xs.length ≤ 4096) :
    ∀ i < j+1, atByte (memStore m (a + num j) b) a i = keyByte xs i := by
  intro i le
  unfold atByte
  by_cases e : i = j
  · subst i; exact (memLoad_memStore _ _ (by decide) (by decide) _).trans eq
  apply Eq.trans _ (old i (by omega))
  apply byteEq
  apply memStore_getElem?_of_ne
  intro t ht hit
  have he : t = 0 := by omega
  subst t
  rw [show BitVec.ofNat 64 0 = 0#64 by decide,BitVec.add_zero] at hit
  exact e (add_ofNat_inj a (show i < 2^64 by omega) (show j < 2^64 by omega) hit).symm

private theorem dataWrite (d : Data m) (e : s.ram = m)
    (lo : 0x20d210 ≤ a.toNat) (hi : a.toNat+n ≤ 0x62a980)
    (off : ∀ x : Word, a.toNat ≤ x.toNat → x.toNat < a.toNat+n → P x) :
    WritableBytes s a n (locked P) := by
  apply areaWrite (Live.area d (by decide) (by decide) lo hi) e
  intro j hj
  have := Pipes.small_add (a := a) (i := j) (by omega)
  exact off _ (by omega) (by omega)

private theorem nameAddr (lt : i < 256) (le : j ≤ 60) :
    (name i + num j).toNat = (base i).toNat+40+j := by
  have := baseNat lt
  have e : (name i).toNat = (base i).toNat + 40 := displaced _ 40 (by omega)
  rw [displaced _ _ (by omega),e]

private theorem nameWr (d : Data s.ram) (lt : i < 256) (le : j ≤ 60) :
    WritableBytes s (name i + num j) 1 (locked (RangeMask (name i) 61)) := by
  have := baseNat lt
  have := nameAddr lt le
  have : (name i).toNat = (base i).toNat + 40 := displaced _ 40 (by omega)
  exact dataWrite d rfl (by omega) (by omega) (fun _ l h => ⟨by omega,by omega⟩)

private theorem copyNameStep {s : View} {j : Nat} (pc : s.pc = 0x204750) (d : Data s.ram)
    (lt : i < 256) (dest : s.g 12 = name i) (ax : s.g 0 = num j)
    (fit : xs.length ≤ 60) (le : j ≤ xs.length) (src : HoldsName s.ram leafA xs)
    (clean : Clean xs) (done : ∀ u < j, atByte s.ram (name i) u = keyByte xs u) :
    ∃ t, Steps (RangeMask (name i) 61) s t ∧ t.pc = 0x20476d ∧
      t.g 0 = num xs.length ∧ (∀ a, a ≠ 0 → a ≠ 1 → t.g a = s.g a) ∧ Data t.ram ∧
      (∀ u < xs.length, atByte t.ram (name i) u = keyByte xs u) := by
  have adr : s.g 0 + 0x629400 = leafA + num j := by rw [ax,BitVec.add_comm]; rfl
  have bound : j ≤ 60 := by omega
  have loc := locLeaf bound
  have z := Steps.refl (RangeMask (name i) 61) s
  have a := z.next i204750 pc (by rw [show i204750.guard s _ = Readable s (s.g 0 + 0x629400) 1 from rfl,adr]
                                  exact d.rd rfl (by omega) (by omega))
  have b := a.next i204757 rfl trivial
  have c := b.next i204759 rfl rfl
  let ch := ((memLoad s.ram (s.g 0 + 0x629400) 8).setWidth 32).setWidth 64
  have ce : ch.setWidth 8 = keyByte xs j := by
    unfold ch; rw [trimByte,adr]; exact src _ le
  have branch : (if ((ch.setWidth 8 &&& ch.setWidth 8) == 0) then 0x20476d#64 else 0x20475b) =
      (if keyByte xs j = 0 then 0x20476d else 0x20475b) := by simp [ce]
  by_cases stop : j = xs.length
  · subst j
    refine ⟨_,c,branch.trans (ite_eq_left (keyEnd xs)),ax,?_,d,done⟩
    intro r _ h
    change put s.g 1 ch r = _
    rw [put,ite_eq_right h]
  have nj : j < xs.length := by omega
  have dst : s.g 12 + (s.g 0 <<< 0) + 0 = name i + num j := by
    rw [dest,ax,BitVec.shiftLeft_zero,addZero]
  have f := c.next i20475b (branch.trans (ite_eq_right (clean j nj))) (by
    change WritableBytes _ (s.g 12 + (s.g 0 <<< 0) + 0) 1 _
    rw [dst]
    exact nameWr d lt bound)
  have g := f.next i20475f rfl trivial
  have t := g.next i204762 rfl trivial
  have u := t.next i204766 rfl rfl
  let v := i204766.step (i204762.step (i20475f.step (i20475b.step
    (i204759.step (i204757.step (i204750.step s))))))
  have mem : v.ram = memStore s.ram (name i + num j) (keyByte xs j) :=
    by change memStore s.ram (s.g 12 + (s.g 0 <<< 0) + 0) (ch.setWidth 8) = _; rw [dst,ce]
  have old : ∀ a, a ≠ 0 → a ≠ 1 → v.g a = s.g a := by
    intro a n0 n1
    change put (put s.g 1 ch) 0 _ a = _
    rw [put,ite_eq_right n0,put,ite_eq_right n1]
  have inc : v.g 0 = num (j+1) := by change s.g 0 + 1 = _; rw [ax,num_inc]
  have next : v.pc = if j+1 = 60 then 0x204768 else 0x204750 := by
    change (if !(condHolds 4 (cmpSpec (v.g 0) (60#64))) then 0x204750#64 else 0x204768) = _
    rw [inc,condHolds_4,cmpSpec_ZF]
    have e : num (j+1) = 60#64 ↔ j+1 = 60 := by
      rw [←BitVec.toNat_inj,num_small (by omega)]
      rfl
    simp [e]
  have d' : Data v.ram := by rw [mem]; exact d.store
  have more : ∀ x < j+1, atByte v.ram (name i) x = keyByte xs x := by
    rw [mem]; exact copyPrefix nj done rfl (by omega)
  by_cases full : j+1 = 60
  · have len : xs.length = 60 := by omega
    have last := u.next i204768 (next.trans (ite_eq_left full)) trivial
    refine ⟨_,last,rfl,by rw [len]; rfl,?_,d',by rw [←show j+1 = xs.length by omega]; exact more⟩
    intro a n0 n1
    change put v.g 0 _ a = _
    rw [put,ite_eq_right n0,old a n0 n1]
  have keep : HoldsName v.ram leafA xs := by
    intro k hk
    rw [mem,atByte,apart _ (by have := nameAddr lt bound; have := baseNat lt; omega)
      (by have := locLeaf (i := k) (by omega); omega) (by
        have := nameAddr lt bound; have := baseNat lt; have := locLeaf (i := k) (by omega); omega)]
    exact src k hk
  obtain ⟨t,f,h,x,y,data,img⟩ := copyNameStep (s := v) (next.trans (ite_eq_right full)) d' lt
    ((old 12 (by decide) (by decide)).trans dest) inc fit nj keep clean more
  exact ⟨_,u.trans f,h,x,fun a n0 n1 => (y a n0 n1).trans (old a n0 n1),data,img⟩
termination_by xs.length - j

private theorem mkdirName (pc : s.pc = 0x204750) (d : Data s.ram)
    (lt : i < 256) (dest : s.g 12 = name i) (ax : s.g 0 = 0)
    (basePtr : s.g 3 + 0x222ae0 = base i) (idx : s.g 13 = num i) (fresh : s.g 15 = 0)
    (fit : xs.length ≤ 60) (src : HoldsName s.ram leafA xs) (clean : Clean xs) :
    ∃ t, Steps (RangeMask (name i) 61) s t ∧ t.pc = 0x20462d ∧
      t.g 0 = 0 ∧ t.g 4 = s.g 4 ∧ ImageAt t.ram (linear (name i)) (xs ++ [0]) := by
  obtain ⟨t,z,pc',x,keep,d',old⟩ := copyNameStep (j := 0) pc d lt dest ax fit (by omega)
    src clean (by intros; omega)
  have addr : t.g 3 + (((t.g 0).setWidth 32).setWidth 64 <<< 0) + 0x222b08 = name i + num xs.length := by
    rw [keep 3 (by decide) (by decide),x,trimIndex (by omega),BitVec.shiftLeft_zero,
      BitVec.add_assoc,BitVec.add_comm (num xs.length),name,←basePtr,BitVec.add_assoc,BitVec.add_assoc]
    rw [←BitVec.add_assoc (0x222ae0 : Word)]; rfl
  have a := z.next i20476d pc' trivial
  have b := a.next i20476f rfl (by
    change WritableBytes _ (t.g 3 + (((t.g 0).setWidth 32).setWidth 64 <<< 0) + 0x222b08) 1 _
    rw [addr]; exact nameWr d' lt fit)
  have c := b.next i204777 rfl trivial
  have f := c.next i20477a rfl trivial
  have g := f.next i20477d rfl rfl
  have h := g.next i2047ab (by
    change (if ((t.g 15 &&& t.g 15) == 0) then 0x2047ab#64 else 0x20477f) = _
    rw [keep 15 (by decide) (by decide),fresh]; rfl) trivial
  have e := h.next i2047ae rfl trivial
  have u := e.next i2047b1 rfl trivial
  have v := u.next i2047b5 rfl trivial
  have y := v.next i2047b8 rfl trivial
  refine ⟨_,y,rfl,?_,keep 4 (by decide) (by decide),?_⟩
  · change BitVec.sshiftRight (t.g 13) 63 &&& t.g 13 = 0
    rw [keep 13 (by decide) (by decide),idx]
    have high : (num i).msb = false := by
      rw [BitVec.msb_eq_decide,decide_eq_false_iff_not,num_small (by omega)]; omega
    have neg : (num i).sshiftRight 63 = 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sshiftRight_of_msb_false high,Nat.shiftRight_eq_div_pow,num_small (by omega)]
      change _ = 0
      omega
    rw [neg]; simp
  · change ImageAt (memStore t.ram (t.g 3 + (((t.g 0).setWidth 32).setWidth 64 <<< 0) + 0x222b08)
      (0#8)) _ _
    rw [addr]
    have image : ImageAt t.ram (linear (name i)) xs := old
    exact imageAdd (0#8) image (by omega)

variable {bp : Word} {d : Nat} {req : Dword} {leaf : Spec.Bytes}

private theorem slotNat (w : Window m sp) (b : bp = sp-8)
    (j : Nat) (hi : j ≤ 200) (off : y = -num j) :
    (bp+y).toNat = sp.toNat - (j+8) := by
  have lo := w.lo
  have p : bp.toNat = sp.toNat-8 := by rw [b,sub8_toNat (by omega)]
  have nj := num_small (i := j) (by omega)
  rw [off,←BitVec.sub_eq_add_neg,sub_word_toNat (by omega),p,nj]; omega

private theorem frameArea (w : Window m sp) (b : bp = sp-8)
    (j : Nat) (off : y = -num j) (le : n ≤ j) (hi : j ≤ 200) : LowArea m (bp+y) n := by
  have := w.lo
  have := w.hi
  have := slotNat w b j hi off
  exact w.stack.area (by omega) (by omega) (by omega) (by omega)

private theorem frameWrite (w : Window m sp) (b : bp = sp-8)
    (j : Nat) (off : y = -num j) (le : n ≤ j) (hi : j ≤ 200)
    (eq : s.ram = m) : WritableBytes s (bp+y) n (locked (StackPart sp)) := by
  have := w.lo
  have := slotNat w b j hi off
  exact writeArea (frameArea w b j off le hi) eq (fun _ h => by
    unfold RangeMask at h; exact ⟨by omega,by omega⟩)

private theorem storeWindow {v : BitVec n} (w : Window m sp) :
    Window (memStore m x v) sp := ⟨w.lo,w.hi,w.stack.store⟩

private structure MkSaved (m : Ram) (bp : Word) (bits id : Dword) (dir : Nat) : Prop where
  mode : memLoad m (bp+0xffffffffffffffc0) 64 = bits.setWidth 64
  user : memLoad m (bp+0xffffffffffffffd4) 32 = id
  parent : memLoad m (bp+0xffffffffffffffb8) 64 = num dir

private structure MkFields (m : Ram) (i : Nat) (id : Word) (bits user : Dword) (dir : Nat) : Prop where
  number : ino m i = id
  len : Spec.size m i = 0
  mode : Spec.mode m i = bits
  uid : Spec.owner m i = user
  parent : Spec.parent m i = BitVec.ofNat 32 dir
  count : links m i = 1
  next : nextId m = id+1

private def newHeader (m : Ram) (i : Nat) (id : Word) (bits user : Dword) (dir : Nat) :=
  let r := memStore m (base i) id
  let r := memStore r 0x4292e0 (id+1)
  let r := memStore r (base i + 16) bits
  let r := memStore r (base i + 20) user
  let r := memStore r (base i + 24) (BitVec.ofNat 32 dir)
  memStore r (base i + 28) (1#32)

private theorem newHeaderFacts (lt : i < 256) (id : Word) (bits user : Dword)
    (dir : Nat) (sz : Spec.size m i = 0) :
    MkFields (newHeader m i id bits user dir) i id bits user dir := by
  have b := baseNat lt
  have p8 : (base i + 8).toNat = (base i).toNat + 8 := displaced _ 8 (by omega)
  have p16 : (base i + 16).toNat = (base i).toNat + 16 := displaced _ 16 (by omega)
  have p20 : (base i + 20).toNat = (base i).toNat + 20 := displaced _ 20 (by omega)
  have p24 : (base i + 24).toNat = (base i).toNat + 24 := displaced _ 24 (by omega)
  have p28 : (base i + 28).toNat = (base i).toNat + 28 := displaced _ 28 (by omega)
  have v : (0x4292e0 : Word).toNat = 0x4292e0 := rfl
  constructor
  all_goals
    simp only [ino,Spec.size,Spec.mode,Spec.owner,Spec.parent,links,nextId,newHeader]
    repeat rw [apart _ (by omega) (by omega) (by omega)]
    first | exact sz | exact memLoad_memStore _ _ (by decide) (by decide) _

private theorem hdrWrite (data : Data s.ram) (lt : i < 256) (j : Nat)
    (adr : x = base i + num j) (le : j+n ≤ 32) :
    WritableBytes s x n (locked (HeaderMask i)) := by
  have := baseNat lt
  have : x.toNat = (base i).toNat + j := by rw [adr,displaced _ _ (by omega)]
  exact dataWrite data rfl (by omega) (by omega) (fun _ l h => .inl ⟨by omega,by omega⟩)

private theorem addField (e : x + 0x222ae0 = base i) (j : Nat)
    (off : y = 0x222ae0 + num j) : x + y = base i + num j := by
  rw [off,←BitVec.add_assoc,e]

private theorem mkdirHeader {bits user : Dword} (pc : s.pc = 0x20470d) (data : Data s.ram)
    (w : Window s.ram sp) (bpEq : s.g 5 = sp-8) (lt : i < 256) (dir : d < 256)
    (saved : MkSaved s.ram (s.g 5) bits user d)
    (ptr : s.g 14 = base i) (off : s.g 3 + 0x222ae0 = base i) :
    ∃ t, Steps (HeaderMask i) s t ∧ t.pc = 0x204750 ∧
      t.ram = newHeader s.ram i (nextId s.ram) bits user d ∧ t.g 0 = 0 ∧
      t.g 4 = s.g 4 ∧ t.g 3 = s.g 3 ∧ t.g 12 = s.g 12 ∧ t.g 13 = s.g 13 ∧ t.g 15 = s.g 15 := by
  have p := baseNat lt
  have l := w.lo
  have h := w.hi
  have sl1 := slotNat w bpEq 64 (by decide) (y := 0xffffffffffffffc0) (by decide)
  have sl2 := slotNat w bpEq 44 (by decide) (y := 0xffffffffffffffd4) (by decide)
  have sl3 := slotNat w bpEq 72 (by decide) (y := 0xffffffffffffffb8) (by decide)
  have e0 : s.g 14 + 0 = base i := by rw [addZero,ptr]
  have e16 : s.g 3 + 0x222af0 = base i + 16 := addField off 16 (by decide)
  have e20 : s.g 3 + 0x222af4 = base i + 20 := addField off 20 (by decide)
  have e24 : s.g 3 + 0x222af8 = base i + 24 := addField off 24 (by decide)
  have e28 : s.g 3 + 0x222afc = base i + 28 := addField off 28 (by decide)
  have p16 : (s.g 3 + 0x222af0).toNat = (base i).toNat + 16 := by rw [e16]; exact displaced _ 16 (by omega)
  have p20 : (s.g 3 + 0x222af4).toNat = (base i).toNat + 20 := by rw [e20]; exact displaced _ 20 (by omega)
  have p0 := congrArg BitVec.toNat e0
  have v : (0x4292e0 : Word).toNat = 0x4292e0 := rfl
  let id := nextId s.ram
  let m1 := memStore s.ram (s.g 14 + 0) id
  let mode := memLoad m1 (s.g 5+0xffffffffffffffc0) 64
  let m2 := memStore m1 0x4292e0 (id+1)
  let m3 := memStore m2 (s.g 3+0x222af0) (mode.setWidth 32)
  let uid := memLoad m3 (s.g 5+0xffffffffffffffd4) 32
  let m4 := memStore m3 (s.g 3+0x222af4) ((uid.setWidth 64).setWidth 32)
  let par := memLoad m4 (s.g 5+0xffffffffffffffb8) 64
  have z := Steps.refl (HeaderMask i) s
  have a := z.next i20470d pc (data.rd rfl (by decide) (by decide))
  have b := a.next i204714 rfl (hdrWrite data lt 0 (e0.trans (BitVec.add_zero _).symm) (by decide))
  have c := b.next i204717 rfl (areaRead (areaStore (frameArea w bpEq 64 (by decide) (by decide) (by decide))) rfl)
  have f := c.next i20471b rfl trivial
  have g := f.next i20471e rfl (dataWrite data.store rfl (by decide) (by decide)
    (fun _ lo hi => .inr ⟨lo,hi⟩))
  have u := g.next i204725 rfl (hdrWrite data.store.store lt 16 e16 (by decide))
  have y := u.next i20472c rfl (areaRead (areaStore (areaStore (areaStore
    (frameArea w bpEq 44 (by decide) (by decide) (by decide))))) rfl)
  have t := y.next i20472f rfl (hdrWrite data.store.store.store lt 20 e20 (by decide))
  have j := t.next i204735 rfl (areaRead (areaStore (areaStore (areaStore (areaStore
    (frameArea w bpEq 72 (by decide) (by decide) (by decide)))))) rfl)
  have r1 := j.next i204739 rfl (hdrWrite data.store.store.store.store lt 24 e24 (by decide))
  have r2 := r1.next i20473f rfl (hdrWrite data.store.store.store.store.store lt 28 e28 (by decide))
  have r3 := r2.next i204749 rfl trivial
  have r4 := r3.next i20474b rfl trivial
  have me : mode = bits.setWidth 64 := by
    unfold mode m1
    rw [apart _ (by omega) (by omega) (by omega),saved.mode]
  have ue : uid = user := by
    unfold uid m3 m2 m1
    repeat rw [apart _ (by omega) (by omega) (by omega)]
    exact saved.user
  have pe : par = num d := by
    unfold par m4 m3 m2 m1
    repeat rw [apart _ (by omega) (by omega) (by omega)]
    exact saved.parent
  refine ⟨_,r4,rfl,?_,?_,rfl,rfl,rfl,rfl,rfl⟩
  · refine Eq.trans (b := memStore (memStore m4 (s.g 3+0x222af8) (par.setWidth 32))
      (s.g 3+0x222afc) (1#32)) (by kernel_rfl) ?_
    rw [pe,narrowIndex dir,e28,e24]
    unfold m4
    rw [ue,lo_of_setWidth64,e20]
    unfold m3
    rw [me,lo_of_setWidth64,e16]
    unfold m2 m1
    rw [e0]
    rfl
  · refine Eq.trans (b := ((par.setWidth 32) ^^^ (par.setWidth 32)).setWidth 64) (by kernel_rfl) ?_
    simp

private theorem clearedSize (zero : ∀ j < 0x2068, atByte m (base i) j = 0) : Spec.size m i = 0 := by
  apply Eq.trans _ (memLoad_memStore m (base i+8) (by decide) (by decide) (0#64))
  apply memLoad_congr
  intro j lt
  apply UInt8.toBitVec_inj.mp
  rw [←memLoad_8,←memLoad_8,BitVec.add_assoc]
  change memLoad m (base i + (num 8 + num j)) 8 = _
  rw [num_add]
  apply Eq.trans (zero (8+j) (by omega))
  rw [←BitVec.add_assoc,memLoad_8]
  change 0#8 = (((memStore m (base i + num 8) (0#64))[base i + num 8 + BitVec.ofNat 64 j]?).getD 0).toBitVec
  rw [memStore_getElem?_self_of_le _ _ _ (by decide) j lt]
  simp [storedByte]

private theorem MkFields.transport {id : Word} {bits user : Dword}
    (h : MkFields m i id bits user d) (lt : i < 256)
    (eq : ∀ x : Word, HeaderMask i x → m'[x]? = m[x]?) :
    MkFields m' i id bits user d := by
  have a := baseNat lt
  have fld (j n : Nat) (bd : j+n/8 ≤ 32) :
      memLoad m' (base i+num j) n = memLoad m (base i+num j) n := by
    have := displaced (base i) j (by omega)
    apply memLoad_eq_of_bytes
    intro t ht
    have := Pipes.small_add (a := base i+num j) (i := t) (by omega)
    exact eq _ (.inl ⟨by omega,by omega⟩)
  have first := fld 0 64 (by decide)
  rw [show base i+num 0 = base i from BitVec.add_zero _] at first
  refine ⟨first.trans h.number,(fld 8 64 (by decide)).trans h.len,(fld 16 32 (by decide)).trans h.mode,
    (fld 20 32 (by decide)).trans h.uid,(fld 24 32 (by decide)).trans h.parent,
    (fld 28 32 (by decide)).trans h.count,Eq.trans ?_ h.next⟩
  apply memLoad_eq_of_bytes
  intro j lt
  have hc : (0x4292e0 : Word).toNat = 0x4292e0 := rfl
  have := Pipes.small_add (a := 0x4292e0) (i := j) (by omega)
  exact eq _ (.inr ⟨by omega,by omega⟩)

private theorem headerBd (lt : i < 256) (hit : HeaderMask i x) :
    ((base i).toNat ≤ x.toNat ∧ x.toNat < (base i).toNat + 32) ∨
      (0x4292e0 ≤ x.toNat ∧ x.toNat < 0x4292e8) := by
  have _ := lt
  exact hit

private theorem nameBd (lt : i < 256) (hit : RangeMask (name i) 61 x) :
    (base i).toNat + 40 ≤ x.toNat ∧ x.toNat < (base i).toNat+101 := by
  have := baseNat lt
  have e : (name i).toNat = (base i).toNat + 40 := displaced _ 40 (by omega)
  unfold RangeMask at hit; omega

private theorem mkEdit (slot : Fin 256) (x : Word)
    (h : HeaderMask slot.val x ∨ RangeMask (name slot.val) 61 x) :
    (Edit.allocate slot).contains x := by
  have := baseNat slot.isLt
  simp only [Edit.contains,nodeBase]
  rcases h with h|h
  · have := headerBd slot.isLt h; omega
  have := nameBd slot.isLt h; omega

private theorem mkdirPublish {bits user : Dword} (slot : Fin 256)
    (o : Ordinary r) (h : Reached r k root 0x20470d) (map : Direct.Mapped r k root)
    (w : Window (r.state k).cpu.external sp) (data : Data (r.state k).cpu.external)
    (bp : reg (stage r k) 5 = sp-8) (dir : d < 256)
    (saved : MkSaved (r.state k).cpu.external (reg (stage r k) 5) bits user d)
    (ptr : reg (stage r k) 14 = base slot.val)
    (off : reg (stage r k) 3 + 0x222ae0 = base slot.val)
    (dest : reg (stage r k) 12 = name slot.val)
    (idx : reg (stage r k) 13 = num slot.val) (fresh : reg (stage r k) 15 = 0)
    (zero : ∀ j < 0x2068, atByte (r.state k).cpu.external (base slot.val) j = 0)
    (fit : leaf.length ≤ 60) (src : HoldsName (r.state k).cpu.external leafA leaf) (clean : Clean leaf) :
    ∃ l, Reached r l root 0x20462d ∧ Direct.Mapped r l root ∧
      reg (stage r l) 4 = reg (stage r k) 4 ∧ reg (stage r l) 0 = 0 ∧
      Flow r k l (Edit.contains (.allocate slot)) ∧
      MkFields (r.state l).cpu.external slot.val (nextId (r.state k).cpu.external) bits user d ∧
      ImageAt (r.state l).cpu.external (linear (name slot.val)) (leaf ++ [0]) := by
  let s := Code.initial r k 0x20470d
  have lt := slot.isLt
  have b := baseNat lt
  obtain ⟨t,z,pc,mem,ax,rsp,rbx,r12,r13,r15⟩ := mkdirHeader (s := s) rfl data w bp lt dir saved ptr off
  have f := effect ⟨_,_,_,o,h,map,beginView⟩ z
  have fields : MkFields t.ram slot.val (nextId (r.state k).cpu.external) bits user d := by
    rw [mem]; exact newHeaderFacts lt _ _ _ _ (clearedSize zero)
  have source : HoldsName t.ram leafA leaf := by
    intro j hj
    have := locLeaf (i := j) (by omega)
    exact (byteEq (f.frame _ (by omega) (fun h => by have := headerBd lt h; omega))).trans (src j hj)
  have data' : Data t.ram := fun x a b => f.live _ (by omega) (data x a b)
  obtain ⟨u,y,endAt,rv,eq,img⟩ := mkdirName pc data' lt (r12.trans dest) ax
    ((congrArg (· + 0x222ae0) rbx).trans off) (r13.trans idx) (r15.trans fresh) fit source clean
  have g := effect f.real y
  obtain ⟨l,seg⟩ := ((z.weaken (fun x a => mkEdit slot x (.inl a))).trans
    (y.weaken (fun x a => mkEdit slot x (.inr a)))).run o h map beginView
  refine ⟨l,seg.dest endAt,seg.map,(seg.model.regs 4).trans (eq.trans rsp),
    (seg.model.regs 0).trans rv,seg.flow,fields.transport lt ?_,?_⟩
  · intro x hit
    have := headerBd lt hit
    exact (seg.model.mem x (.inl (by omega))).trans (g.frame x (by omega)
      (fun h => by have := nameBd lt h; omega))
  · intro j hj
    have le : j ≤ 60 := by simp only [List.length_append,List.length_cons,List.length_nil] at hj; omega
    have loc : (linear (name slot.val) j).toNat = (base slot.val).toNat + 40 + j := nameAddr lt le
    exact (byteEq (seg.model.mem _ (.inl (by omega)))).trans (img j hj)

private theorem canBits (b : Dword) :
    (((((~~~b).setWidth 64).setWidth 8) &&& 3#8) == 0) = ((b &&& 3#32) == 3#32) := by
  have high (i : Nat) (h : 2 ≤ i) (l : i < 32) : (3#32).getLsbD i = false := by
    exact (by decide : ∀ j : Fin 32, 2 ≤ j.val → (3#32).getLsbD j.val = false) ⟨i,l⟩ h
  have low (i : Nat) (h : 2 ≤ i) (l : i < 8) : (3#8).getLsbD i = false := by
    exact (by decide : ∀ j : Fin 8, 2 ≤ j.val → (3#8).getLsbD j.val = false) ⟨i,l⟩ h
  have trunc : ((~~~b).setWidth 64).setWidth 8 = (~~~b).setWidth 8 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    omega
  rw [trunc,Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i lt
    by_cases e : 2 ≤ i
    · rw [BitVec.getLsbD_and,high _ e lt]; simp
    have a := congrArg (fun x : Byte => x.getLsbD i) h
    have hi : i < 8 := by omega
    have ha : (3#8).getLsbD i = true := by
      rcases (by omega : i = 0 ∨ i = 1) with rfl|rfl <;> decide
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_setWidth,BitVec.getLsbD_not,ha] at a
    simp [hi,lt] at a
    simp; exact fun _ => a
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i lt
    by_cases e : 2 ≤ i
    · rw [BitVec.getLsbD_and,low _ e lt]; simp
    have a := congrArg (fun x : Dword => x.getLsbD i) h
    have hi : i < 32 := by omega
    have ha : (3#32).getLsbD i = true := by
      rcases (by omega : i = 0 ∨ i = 1) with rfl|rfl <;> decide
    simp [ha] at a
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_setWidth,BitVec.getLsbD_not,a]
    simp [hi,lt]

private def createCheck (mode owner user : Dword) :=
  let c := mode.setWidth 64
  let shift := (((c.setWidth 32).setWidth 64).setWidth 32 >>> 6).setWidth 64
  let eq := condHolds 4 (cmpSpec owner ((user.setWidth 64).setWidth 32))
  let pick := (if !eq then c.setWidth 32 else shift.setWidth 32).setWidth 64
  ((((~~~(pick.setWidth 32)).setWidth 64).setWidth 8) &&& (3#8)) == 0

private theorem createCheckEq (m : Ram) (who : Fin 16) (d : Nat) :
    createCheck (mode m d) (Spec.owner m d) (uid m who) = mayCreate m who d := by
  simp only [createCheck,lo_of_setWidth64,condHolds_4,cmpSpec_ZF,canBits,mayCreate]
  by_cases e : uid m who = Spec.owner m d
  · simp [e]
  simp [e,Ne.symm e]

private def denyCreate (m : Ram) (who : Fin 16) (d : Nat) : Option Word :=
  if links m d = 0 then some enoent else
  if mayCreate m who d then
    if nextId m = 0xffffffffffffffff then some enospc else none
  else some eacces

private def MkNext (s : View) (bits user : Dword) (d : Nat) : Option Word → Prop
  | some e => s.pc = 0x20462d ∧ s.g 0 = e
  | none => s.pc = 0x2046e0 ∧ s.g 13 = 1 ∧ s.g 12 = 0x224b70 ∧
      MkSaved s.ram (s.g 5) bits user d

private theorem mkdirCheck
    (pc : s.pc = 0x204628) (w : Window s.ram sp) (data : Data s.ram)
    (bp : s.g 5 = sp-8) (ax : s.g 0 = 0) (proc : s.g 3 = Roles.procAddr who)
    (lt : d < 256)
    (pub : Published s.ram (parentSlot .mkdir sp) (targetSlot .mkdir sp) (.ok d none leaf))
    (nonempty : leaf ≠ []) (clean : Clean leaf) :
    ∃ t, Steps (StackPart sp) s t ∧ t.g 4 = s.g 4 ∧ t.g 5 = s.g 5 ∧
      MkNext t (mkdirBits ((s.g 14).setWidth 32)) (uid s.ram who) d (denyCreate s.ram who d) := by
  have lo := w.lo
  have hi := w.hi
  have b := baseNat lt
  have px := procNat who
  have pu : (Roles.procAddr who + 0x2bc).toNat = (Roles.procAddr who).toNat + 0x2bc :=
    displaced _ 0x2bc (by omega)
  have b16 : (base d + 16).toNat = (base d).toNat + 16 := displaced _ 16 (by omega)
  have b20 : (base d + 20).toNat = (base d).toNat + 20 := displaced _ 20 (by omega)
  have b28 : (base d + 28).toNat = (base d).toNat + 28 := displaced _ 28 (by omega)
  have sl1 := slotNat w bp 64 (by decide) (y := 0xffffffffffffffc0) (by decide)
  have sl2 := slotNat w bp 44 (by decide) (y := 0xffffffffffffffd4) (by decide)
  have sl3 := slotNat w bp 72 (by decide) (y := 0xffffffffffffffb8) (by decide)
  have target : memLoad s.ram (s.g 5+0xffffffffffffffd0) 32 = 0xffffffff#32 := by
    rw [bp]; exact pub.2.1
  have nz : memLoad s.ram 0x629400 8 ≠ 0#8 := by
    have eq : memLoad s.ram 0x629400 8 = keyByte leaf 0 := pub.2.2 0 (Nat.zero_le _)
    exact eq ▸ clean 0 (List.length_pos_iff.mpr nonempty)
  let parent := (memLoad s.ram (s.g 5+0xffffffffffffffcc) 32).setWidth 64
  have dir : parent = num d := by
    have e : memLoad s.ram (s.g 5+0xffffffffffffffcc) 32 = BitVec.ofNat 32 d := by
      rw [bp]; exact pub.1
    unfold parent; rw [e,slotWord32 lt]
  let m1 := memStore s.ram (s.g 5+0xffffffffffffffb8) parent
  let off := strideAt parent
  have reg : off + 0x222ae0 = base d := slotAddr lt dir
  have a16 : off+0x222af0 = base d+16 := addField reg 16 (by decide)
  have a20 : off+0x222af4 = base d+20 := addField reg 20 (by decide)
  have a28 : off+0x222afc = base d+28 := addField reg 28 (by decide)
  have linksEq : memLoad m1 (off+0x222afc) 32 = links s.ram d := by
    unfold m1; rw [a28,apart _ (by omega) (by omega) (by omega)]; rfl
  have z := Steps.refl (StackPart sp) s
  have a := z.next i204628 pc trivial
  have b1 := a.next i20462b rfl rfl
  have c := b1.next i204644 (by
    change (if ((s.g 0 &&& s.g 0) == 0) then 0x204644#64 else 0x20462d) = _
    rw [ax]; rfl) (areaRead (frameArea w bp 48 (by decide) (by decide) (by decide)) rfl)
  have u := c.next i204648 rfl trivial
  have y := u.next i20464f rfl rfl
  have j := y.next i204651 (by
    change (if !(condHolds 4 (cmpSpec (memLoad s.ram (s.g 5+0xffffffffffffffd0) 32) (0xffffffff#32)))
      then 0x20462d#64 else 0x204651) = _
    rw [target]; rfl) (data.rd rfl (by decide) (by decide))
  have k := j.next i204658 rfl rfl
  have l := k.next i20465a (nextByNe nz) (areaRead (frameArea w bp 52 (by decide) (by decide) (by decide)) rfl)
  have p := l.next i20465d rfl (frameWrite w bp 72 (by decide) (by decide) (by decide) rfl)
  have q := p.next i204661 rfl trivial
  have r := q.next i204668 rfl (by
    change Readable _ (off+0x222afc) 4
    rw [a28]; exact data.store.rd rfl (by omega) (by omega))
  have t := r.next i20466f rfl rfl
  unfold denyCreate
  by_cases linked : links s.ram d = 0
  · rw [ite_eq_left linked]
    have t1 := t.next i20479f (nextByEq (linksEq.trans linked)) trivial
    have t2 := t1.next i2047a6 rfl trivial
    exact ⟨_,t2,rfl,rfl,rfl,rfl⟩
  rw [ite_eq_right linked]
  let id := memLoad m1 (s.g 3+0x2bc) 32
  let mode' := memLoad m1 (off+0x222af0) 32
  let m2 := memStore m1 (s.g 5+0xffffffffffffffd4) ((id.setWidth 64).setWidth 32)
  let owner' := memLoad m2 (off+0x222af4) 32
  have idEq : id = uid s.ram who := by
    unfold id m1; rw [proc,apart _ (by omega) (by omega) (by omega)]; rfl
  have modeEq : mode' = mode s.ram d := by
    unfold mode' m1; rw [a16,apart _ (by omega) (by omega) (by omega)]; rfl
  have ownEq : owner' = Spec.owner s.ram d := by
    unfold owner' m2 m1
    rw [a20,apart _ (by omega) (by omega) (by omega),apart _ (by omega) (by omega) (by omega)]
    rfl
  have t1 := t.next i204675 (nextByNe (fun e => linked (linksEq.symm.trans e))) (by
    change Readable _ (s.g 3+0x2bc) 4
    rw [proc]; exact data.store.rd rfl (by omega) (by omega))
  have t2 := t1.next i20467b rfl (by
    change Readable _ (off+0x222af0) 4
    rw [a16]; exact data.store.rd rfl (by omega) (by omega))
  have t3 := t2.next i204681 rfl trivial
  have t4 := t3.next i204683 rfl trivial
  have t5 := t4.next i204686 rfl (frameWrite (storeWindow w) bp 44 (by decide) (by decide) (by decide) rfl)
  have t6 := t5.next i204689 rfl (by
    change Readable _ (off+0x222af4) 4
    rw [a20]; exact data.store.store.rd rfl (by omega) (by omega))
  have t7 := t6.next i20468f rfl rfl
  have t8 := t7.next i204692 rfl trivial
  have t9 := t8.next i204694 rfl trivial
  have t10 := t9.next i20469b rfl trivial
  have t11 := t10.next i20469e rfl rfl
  have check : createCheck mode' owner' id = mayCreate s.ram who d := by
    rw [idEq,modeEq,ownEq,createCheckEq]
  have br : (if !(createCheck mode' owner' id) then 0x20462d#64 else 0x2046a0) =
      (if mayCreate s.ram who d then 0x2046a0 else 0x20462d) := by rw [check]; cases mayCreate s.ram who d <;> rfl
  by_cases allowed : mayCreate s.ram who d = true
  case neg =>
    rw [ite_eq_right allowed]
    exact ⟨_,t11,rfl,rfl,br.trans (ite_eq_right allowed),rfl⟩
  rw [ite_eq_left allowed]
  have v := t11.next i2046a0 (br.trans (ite_eq_left allowed)) trivial
  have v1 := v.next i2046a7 rfl (data.store.store.rd rfl (by decide) (by decide))
  have v2 := v1.next i2046af rfl rfl
  have next : memLoad m2 0x4292e0 64 = nextId s.ram := by
    have : (0x4292e0 : Word).toNat = 0x4292e0 := rfl
    unfold m2 m1
    rw [apart _ (by omega) (by omega) (by omega),apart _ (by omega) (by omega) (by omega)]
    rfl
  by_cases full : nextId s.ram = 0xffffffffffffffff
  · rw [ite_eq_left full]
    have v3 := v2.next i2047ae (nextByEq (next.trans full)) trivial
    have v4 := v3.next i2047b1 rfl trivial
    have v5 := v4.next i2047b5 rfl trivial
    have v6 := v5.next i2047b8 rfl trivial
    exact ⟨_,v6,rfl,rfl,rfl,(by decide : BitVec.sshiftRight (0xffffffffffffffe4#64) 63 &&& 0xffffffffffffffe4#64 = enospc)⟩
  rw [ite_eq_right full]
  have a1 := v2.next i2046b5 (nextByNe (fun e => full (next.symm.trans e))) trivial
  have a2 := a1.next i2046bc rfl trivial
  have a3 := a2.next i2046c3 rfl trivial
  have a4 := a3.next i2046c9 rfl trivial
  have a5 := a4.next i2046cf rfl (frameWrite (storeWindow (storeWindow w)) bp 64 (by decide)
    (by decide) (by decide) rfl)
  have a6 := a5.next i2046d3 rfl trivial
  let bits := (((((s.g 14).setWidth 32 &&& 0x1ff).setWidth 64).setWidth 32) ||| 0x4000).setWidth 64
  let m3 := memStore m2 (s.g 5+0xffffffffffffffc0) bits
  refine ⟨_,a6,rfl,rfl,rfl,rfl,rfl,?_⟩
  change MkSaved m3 (s.g 5) _ _ _
  constructor
  · unfold m3
    rw [memLoad_memStore _ _ (by decide) (by decide)]
    unfold bits; rw [lo_of_setWidth64]; rfl
  · unfold m3 m2
    rw [apart _ (by omega) (by omega) (by omega),memLoad_memStore _ _ (by decide) (by decide),
      lo_of_setWidth64,idEq]
  · unfold m3 m2 m1
    rw [apart _ (by omega) (by omega) (by omega),apart _ (by omega) (by omega) (by omega),
      memLoad_memStore _ _ (by decide) (by decide),dir]

private theorem SameTables.free (h : SameTables m m') : freeSlot m' = freeSlot m := by
  suffices ∀ n j, j+n ≤ 256 →
      seek (fun t => ino m' t == 0) j n = seek (fun t => ino m t == 0) j n from this 255 1 (by decide)
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro j bound
    have eq : ino m' j = ino m j := by
      have := baseNat (i := j) (by omega)
      exact h.get _ _ (by omega) (by omega)
    rw [seek,seek,eq,ih (j+1) (by omega)]

private theorem SameTables.deny (h : SameTables m m') (who : Fin 16) (lt : d < 256) :
    denyCreate m' who d = denyCreate m who d := by
  have mo : mode m' d = mode m d := h.node lt 16 32 (by decide)
  have own : Spec.owner m' d = Spec.owner m d := h.node lt 20 32 (by decide)
  have id : uid m' who = uid m who := h.proc who 0x2bc (by decide)
  have l : links m' d = links m d := h.node lt 28 32 (by decide)
  have n : nextId m' = nextId m := h.get _ _ (by decide) (by decide)
  unfold denyCreate mayCreate
  rw [mo,own,id,l,n]

private theorem mirrorWord (u : Mirrors r k s) (a : Word) (bits : Nat)
    (hi : a.toNat + bits/8 ≤ 0x1600000) :
    memLoad (r.state k).cpu.external a bits = memLoad s.ram a bits := by
  apply memLoad_eq_of_bytes
  intro j hj
  exact u.mem _ (.inl (by rw [Pipes.small_add (by omega)]; omega))

private theorem callerTables (w : Window (r.state k).cpu.external sp)
    (fl : Flow r k l (CallerWrites sp)) :
    SameTables (r.state k).cpu.external (r.state l).cpu.external := by
  intro x ha
  have := ha.2
  exact fl.frame _ (.inl (by omega)) (fun hit => by have := outside w x hit; omega)

private theorem callerCell (w : Window (r.state k).cpu.external sp)
    (cell : Contains (r.state k).cpu.external sp ret)
    (fl : Flow r k l (CallerWrites sp)) : Contains (r.state l).cpu.external sp ret := by
  have := w.lo
  exact cell.above (Nat.le_refl _) (fun x l h => fl.frame _ (.inl h)
    (fun hit => by have := outside w x hit; omega))

private theorem stackName (h : HoldsName (r.state k).cpu.external leafA leaf)
    (fit : leaf.length ≤ 60) (fl : Flow r k l (StackPart sp)) :
    HoldsName (r.state l).cpu.external leafA leaf := by
  intro j le
  have := locLeaf (i := j) (by omega)
  exact (byteEq (fl.frame _ (.inl (by omega)) (fun hit => by have := hit.1; omega))).trans (h j le)

private theorem clearedBounds (w : Window m sp) (ptr : x = sp - num 96 + 8)
    (slot : Fin 256) (hit : ZeroWrites x (base slot.val) 0x2068 y) :
    (sp.toNat-104 ≤ y.toNat ∧ y.toNat < sp.toNat-88) ∨
    (sp.toNat-64 ≤ y.toNat ∧ y.toNat < sp.toNat-56) ∨
    (nodeBase slot ≤ y.toNat ∧ y.toNat < nodeBase slot+0x2068) := by
  have lo := w.lo
  have hi := w.hi
  have pos : (sp - num 96).toNat = sp.toNat - 96 := by
    rw [sub_word_toNat (by change 96 ≤ sp.toNat; omega)]; rfl
  have val : x.toNat = sp.toNat - 96 + 8 := by
    rw [ptr,show (sp - num 96 + 8).toNat = (sp - num 96).toNat + 8 from
      displaced _ 8 (by omega),pos]
  have : (base slot.val).toNat = nodeBase slot := baseNat slot.isLt
  unfold ZeroWrites ScanWrites RangeMask at hit
  omega

private theorem afterClear {slot : Fin 256} {bits user : Dword}
    (w : Window (r.state k).cpu.external sp) (ptr : reg (stage r k) 4 = sp - num 96 + 8)
    (basePtr : bp = sp-8) (fit : leaf.length ≤ 60)
    (saved : MkSaved (r.state k).cpu.external bp bits user d)
    (src : HoldsName (r.state k).cpu.external leafA leaf)
    (fl : Flow r k l (ZeroWrites (reg (stage r k) 4) (base slot.val) 0x2068)) :
    MkSaved (r.state l).cpu.external bp bits user d ∧ HoldsName (r.state l).cpu.external leafA leaf ∧
    nextId (r.state l).cpu.external = nextId (r.state k).cpu.external ∧
    Flow r k l (Mask sp pathBuffers (.allocate slot)) := by
  have lo := w.lo
  have hi := w.hi
  have lim : nodeBase slot + 0x2068 ≤ 0x4292e0 := by unfold nodeBase; have := slot.isLt; omega
  have sl1 := slotNat w basePtr 64 (by decide) (y := 0xffffffffffffffc0) (by decide)
  have sl2 := slotNat w basePtr 44 (by decide) (y := 0xffffffffffffffd4) (by decide)
  have sl3 := slotNat w basePtr 72 (by decide) (y := 0xffffffffffffffb8) (by decide)
  have cnt : (0x4292e0 : Word).toNat = 0x4292e0 := rfl
  have keep (a : Word) (bits : Nat) (bd : a.toNat+bits/8 ≤ 0x1600000)
      (off : 0x4292e0 ≤ a.toNat ∧ (a.toNat+bits/8 ≤ sp.toNat-104 ∨
        (sp.toNat-88 ≤ a.toNat ∧ a.toNat+bits/8 ≤ sp.toNat-64) ∨ sp.toNat-56 ≤ a.toNat)) :
      memLoad (r.state l).cpu.external a bits = memLoad (r.state k).cpu.external a bits := by
    apply flowMemLoadEq fl a bits bd
    intro j lt hit
    have := Pipes.small_add (a := a) (i := j) (by omega)
    have := clearedBounds w ptr slot hit
    omega
  refine ⟨⟨(keep _ _ (by omega) (by omega)).trans saved.mode,
    (keep _ _ (by omega) (by omega)).trans saved.user,
    (keep _ _ (by omega) (by omega)).trans saved.parent⟩,?_,keep _ _ (by omega) (by omega),fl.allow ?_⟩
  · intro j hj
    have := locLeaf (i := j) (by omega)
    exact (keep (leafA+num j) 8 (by omega) (by omega)).trans (src j hj)
  · intro x hit
    rcases clearedBounds w ptr slot hit with h|h|h
    · exact .inl ⟨by omega,by omega⟩
    · exact .inl ⟨by omega,by omega⟩
    exact .inr (.inr (.inl h))

private theorem maskCell {e : Edit}
    (w : Window (r.state k).cpu.external sp) (cell : Contains (r.state k).cpu.external sp ret)
    (fl : Flow r k l (Mask sp pathBuffers e)) : Contains (r.state l).cpu.external sp ret := by
  have := w.lo
  apply cell.above (Nat.le_refl _)
  intro x a b
  apply fl.frame x (.inl b)
  rintro (hit|hit|hit)
  · have := hit.2; omega
  · have := outside w _ (.inr hit.2); omega
  have := editBounds hit; omega

private theorem maskMap {e : Edit}
    (w : Window (r.state k).cpu.external sp) (map : Direct.Mapped r k root)
    (fl : Flow r k l (Mask sp pathBuffers e)) : Direct.Mapped r l root := by
  apply fl.mapped map
  intro x hx hit
  have lo : 0x1a00000 ≤ x.toNat := hx.1
  rcases hit with hit|hit|hit
  · have := boundedWrites w _ (.inl hit); omega
  · have := boundedWrites w _ (.inr hit.2); omega
  have := editBounds hit; omega

def MkdirReply (r : KernelRun) (k l : Nat) (root ret : Word) (who : Fin 16)
    (xs : Spec.Bytes) (req : Dword) (rv : Word) :=
  let m := (r.state k).cpu.external
  let sp := reg (stage r k) 4
  if rv = 0 then
    ∃ (slot : Fin 256) (d : Nat) (leaf : Spec.Bytes),
      resolvePath m who xs = .ok d none leaf ∧ freeSlot m = some slot.val ∧
      Complete r k l root ret 0 (.allocate slot) (Mask sp pathBuffers (.allocate slot)) ∧
      Initialized m (r.state l).cpu.external who slot.val d leaf req
  else Complete r k l root ret rv .none (CallerWrites sp)

private theorem mkdirAlloc
    (o : Ordinary r) (w : Window (r.state k).cpu.external (reg (stage r k) 4))
    (map : Direct.Mapped r k root)
    (cell : Contains (r.state k).cpu.external (reg (stage r k) 4) ret)
    (low : ret.toNat < 2^32) (data : Data (r.state k).cpu.external)
    (eq : resolvePath (r.state k).cpu.external who xs = .ok d none leaf)
    (dir : d < 256) (fit : leaf.length ≤ 60) (clean : Clean leaf)
    (fl : Flow r k l (CallerWrites (reg (stage r k) 4)))
    (pc : Reached r l root 0x2046e0)
    (bp : reg (stage r l) 5 = reg (stage r k) 4-8)
    (ptr : reg (stage r l) 4 = reg (stage r k) 4 - num 96 + 8)
    (idx : reg (stage r l) 13 = 1) (namePtr : reg (stage r l) 12 = 0x224b70)
    (saved : MkSaved (r.state l).cpu.external (reg (stage r l) 5) (mkdirBits req)
      (uid (r.state k).cpu.external who) d) (src : HoldsName (r.state l).cpu.external leafA leaf) :
    ∃ j, MkdirReply r k j root ret who xs req (if freeSlot (r.state k).cpu.external = none then enospc else 0) := by
  have same := callerTables w fl
  have run := mkdir_scan_clear o pc (callerMap w map fl) (w.move fl) (data.move fl) ptr
    (callerCell w cell fl) low idx namePtr
  dsimp only at run
  rcases run with ⟨none,j,dest,rsp,val,f,_⟩|⟨slot,free,_,_,_,a,h,p,b,r14,r3,r12,r13,r15,zero,_,clear⟩
  · rw [same.free] at none
    rw [ite_eq_left none]
    refine ⟨j,?_⟩
    dsimp only [MkdirReply]
    rw [ite_eq_right (by decide)]
    exact noEdit w dest rsp val (fl.trans (f.allow (fun _ h => False.elim h)))
  rw [same.free] at free
  rw [ite_eq_right (by rw [free]; simp)]
  obtain ⟨saved',src',id,cl⟩ := afterClear (slot := slot) (w.move fl) ptr bp fit saved src clear.1
  rw [←b] at saved'
  have before := (fl.allow (callerMask w (fun _ h => h))).trans cl
  obtain ⟨a',dest,mp,rsp,rv,pub,fields,img⟩ := mkdirPublish slot o h (maskMap w map before)
    (w.move before) (data.move before) (b.trans bp) dir saved' r14 r3 r12 r13 r15 zero fit src' clean
  have span := before.trans (pub.allow (fun _ h => .inr (.inr h)))
  obtain ⟨j,pc',rsp',val,endFl⟩ := outerRet .mkdir o dest mp (w.move span)
    (rsp.trans (p.trans ptr)) (maskCell w cell span).value low
  have total := span.trans (endFl.allow (fun _ h => False.elim h))
  have keep := preserve total
  have next : nextId (r.state l).cpu.external = nextId (r.state k).cpu.external :=
    same.get _ _ (by decide) (by decide)
  rw [id,next] at fields
  have final := fields.transport (m' := (r.state j).cpu.external) slot.isLt (fun x hit => by
    have := editBounds (mkEdit slot x (.inl hit))
    exact endFl.frame x (.inl (by omega)) (fun h => h))
  refine ⟨j,?_⟩
  dsimp only [MkdirReply]
  rw [ite_eq_left rfl]
  refine ⟨slot,d,leaf,eq,free,⟨pc',rsp',val.trans rv,total,keep⟩,final.number,final.len,
    final.mode,final.uid,final.parent,final.count,final.next,keepImage endFl ?_ img,?_,keep.descriptors⟩
  · intro j hj
    have le : j ≤ 60 := by simp only [List.length_append,List.length_cons,List.length_nil] at hj; omega
    have := baseNat slot.isLt
    have := nameAddr slot.isLt le
    exact .inl (by unfold linear; omega)
  · intro i lt active j hj
    have available := free_first (r.state k).cpu.external
    rw [free] at available
    have ne : i ≠ slot.val := fun e => active (e.symm ▸ available.2.2.1)
    have := baseNat lt
    have := displaced (base i) j (by omega)
    apply keep.tables _ ⟨by omega,by omega⟩
    simp only [Edit.contains,nodeBase]
    omega

private theorem mkStatus (enabled : hasFs m who) (eq : resolvePath m who xs = .ok d none leaf)
    (ne : leaf ≠ []) (req : Dword) :
    (mkdirCall m who xs req).1 =
      (denyCreate m who d).getD (if freeSlot m = none then enospc else 0) ∧
    (∀ e, denyCreate m who d = some e → e ≠ 0) := by
  have nonempty := List.isEmpty_eq_false_iff.mpr ne
  rw [mkdirCall,ite_eq_right enabled,eq,mkdirResult,nonempty,ite_eq_right (by decide)]
  unfold denyCreate
  split
  · exact ⟨rfl,fun e h => by cases h; decide⟩
  split
  · split
    · exact ⟨rfl,fun e h => by cases h; decide⟩
    cases freeSlot m <;> simp
  exact ⟨rfl,fun e h => by cases h; decide⟩

private theorem mkdirFail {e : Word} (nz : e ≠ 0)
    (w : Window (r.state k).cpu.external (reg (stage r k) 4))
    (pc : Reached r l root ret) (ptr : reg (stage r l) 4 = reg (stage r k) 4 + 8)
    (val : reg (stage r l) 0 = e) (fl : Flow r k l (CallerWrites (reg (stage r k) 4))) :
    MkdirReply r k l root ret who xs req e := by
  dsimp only [MkdirReply]
  rw [ite_eq_right nz]; exact noEdit w pc ptr val fl

theorem sys_mkdir_direct (o : Ordinary r) (h : Reached r k root 0x2045f0)
    (map : Direct.Mapped r k root) (w : Window (r.state k).cpu.external (reg (stage r k) 4))
    (cell : Contains (r.state k).cpu.external (reg (stage r k) 4) ret) (low : ret.toNat < 2^32)
    (data : Data (r.state k).cpu.external) (proc : reg (stage r k) 7 = Roles.procAddr who)
    (arg : reg (stage r k) 6 = src) (pg : CharPages (r.state k).cpu.external who src 256)
    (path : UserPath (r.state k).cpu.external who src xs) (ne : 0 < xs.length)
    (tree : Tree (r.state k).cpu.external) (cur : cwd (r.state k).cpu.external who < 256) :
    ∃ j, MkdirReply r k j root ret who xs (lo (stage r k) 2)
      (mkdirCall (r.state k).cpu.external who xs (lo (stage r k) 2)).1 := by
  by_cases on : hasFs (r.state k).cpu.external who
  case neg =>
    have off : memLoad (r.state k).cpu.external (Roles.procAddr who + 0x2c4) 32 = 0 := Classical.byContradiction on
    have rd : LowArea (r.state k).cpu.external (fsFlag r k) 4 := by
      unfold fsFlag; rw [proc]; exact procField data who (n := 0x2c4) (by decide)
    have z := sys_mkdir_denied o h rfl cell low rd.1 (by unfold fsFlag; rw [proc]; exact off)
    rw [mkdirCall,ite_eq_left off]
    exact ⟨_,mkdirFail (e := eacces) (by decide) w z.result.dest z.result.rsp z.result.rax
      (z.result.flow.allow (fun _ h => False.elim h))⟩
  obtain ⟨l,z⟩ := caller .mkdir o h map w cell data (fun _ => on) proc arg pg path ne tree cur
  cases eq : resolvePath (r.state k).cpu.external who xs with
  | error e =>
    rw [eq] at z
    obtain ⟨j,d,ptr,val,fl⟩ := errorRet o z low
    rw [mkdirCall,ite_eq_right on,eq,mkdirResult]
    exact ⟨_,mkdirFail (errCode z.well) w d ptr val fl⟩
  | ok dir v leaf =>
    rw [eq] at z
    cases v with
    | some i =>
      have idx : memLoad (r.state l).cpu.external (reg (stage r l) 5+0xffffffffffffffd0) 32 ≠
          0xffffffff#32 := by
        rw [z.bp]
        exact fun e => active32 (z.well.2.1 i rfl) (z.pub.2.1.symm.trans e)
      obtain ⟨j,dest,rsp,val,fl,_⟩ := mkdir_present o z.dest z.map z.w z.bp z.val idx z.ptr z.cell low
      rw [mkdirCall,ite_eq_right on,eq,mkdirResult]
      exact ⟨_,mkdirFail (e := eexist) (by decide) w dest rsp val
        (z.flow.trans (fl.allow (fun _ h => False.elim h)))⟩
    | none =>
      obtain ⟨nonempty,clean⟩ := freshLeaf path.nz eq
      have lt := z.well.1
      have fit := z.well.2.2
      have status := mkStatus on eq nonempty (lo (stage r k) 2)
      rw [status.1]
      obtain ⟨t,f,rsp,rbp,next⟩ := mkdirCheck (s := Code.initial r l 0x204628) rfl z.w z.data z.bp
        z.val (z.r3.trans proc) lt z.pub nonempty clean
      obtain ⟨a,u⟩ := f.run o z.dest z.map beginView
      have before := z.flow.trans (u.flow.allow (fun _ h => .inl h))
      have ptr := (u.model.regs 4).trans (rsp.trans z.ptr)
      have bp := (u.model.regs 5).trans (rbp.trans z.bp)
      change MkNext t (mkdirBits ((reg (stage r l) 14).setWidth 32)) (uid (r.state l).cpu.external who)
        dir (denyCreate (r.state l).cpu.external who dir) at next
      have user : uid (r.state l).cpu.external who = uid (r.state k).cpu.external who :=
        z.same.proc who 0x2bc (by decide)
      have req : reg (stage r l) 14 = reg (stage r k) 2 := z.r14
      rw [z.same.deny who lt,user,req] at next
      cases choice : denyCreate (r.state k).cpu.external who dir with
      | some e =>
        rw [choice,MkNext] at next
        obtain ⟨j,d,p,v,y⟩ := outerRet .mkdir o (u.dest next.1) u.map (w.move before) ptr
          (callerCell w cell before).value low
        exact ⟨_,mkdirFail (status.2 e choice) w d p (v.trans ((u.model.regs 0).trans next.2))
          (before.trans (y.allow (fun _ h => False.elim h)))⟩
      | none =>
        rw [choice,MkNext] at next
        obtain ⟨pc,idx,np,saved⟩ := next
        apply mkdirAlloc o w map cell low data eq lt fit clean before (u.dest pc) bp ptr
          ((u.model.regs 13).trans idx) ((u.model.regs 12).trans np) _ (stackName z.pub.2.2 fit u.flow)
        have := w.hi
        have := w.lo
        have b : t.g 5 = reg (stage r k) 4-8 := rbp.trans z.bp
        have := slotNat w b 64 (by decide) (y := 0xffffffffffffffc0) (by decide)
        have := slotNat w b 44 (by decide) (y := 0xffffffffffffffd4) (by decide)
        have := slotNat w b 72 (by decide) (y := 0xffffffffffffffb8) (by decide)
        rw [u.model.regs]
        exact ⟨(mirrorWord u.model _ _ (by omega)).trans saved.mode,
          (mirrorWord u.model _ _ (by omega)).trans saved.user,
          (mirrorWord u.model _ _ (by omega)).trans saved.parent⟩

private structure NameBytes (m : Ram) (i : Nat) (xs : Spec.Bytes) : Prop where
  len : xs.length ≤ 60
  clean : Clean xs
  bytes : ImageAt m (linear (name i)) xs
  last : xs.length < 60 → atByte m (name i) xs.length = 0

private theorem beforeZero (bs : Spec.Bytes) :
    let text := bs.takeWhile (· != 0)
    Clean text ∧ (∀ j < text.length, keyByte bs j = keyByte text j) ∧
    (text.length < bs.length → keyByte bs text.length = 0) := by
  induction bs with
  | nil => exact ⟨by intro j h; contradiction,by intro j h; contradiction,by intro h; contradiction⟩
  | cons b bs ih =>
    by_cases e : b = 0
    · subst b; simp [Clean,keyByte]
    have pass : (b != 0) = true := bne_iff_ne.mpr e
    simp only [List.takeWhile_cons,pass,↓reduceIte,List.length_cons]
    obtain ⟨a,eq,stop⟩ := ih
    constructor
    · intro j lt
      cases j with
      | zero => exact e
      | succ j => exact a j (Nat.lt_of_succ_lt_succ lt)
    constructor
    · intro j lt
      cases j with
      | zero => rfl
      | succ j => exact eq j (Nat.lt_of_succ_lt_succ lt)
    · intro lt; exact stop (Nat.lt_of_succ_lt_succ lt)

private theorem inodeName (m : Ram) (i : Nat) : NameBytes m i (nodeName m i) := by
  obtain ⟨clean,eq,last⟩ := beforeZero (Spec.readBytes m (name i) 60)
  have read (j : Nat) (lt : j < 60) : atByte m (name i) j = keyByte (Spec.readBytes m (name i) 60) j := by
    simp [Spec.readBytes,keyByte,lt]
  have b := name_length m i
  refine ⟨b,clean,fun j lt => (read j (by omega)).trans (eq _ lt),fun lt => ?_⟩
  exact (read _ lt).trans (last (by simpa only [nodeName,Spec.readBytes,List.length_map,List.length_range] using lt))

private theorem NameBytes.move (n : NameBytes m i xs) (lt : i < 256)
    (eq : SameTables m m') : NameBytes m' i xs := by
  have get (j : Nat) (le : j < 60) : atByte m' (name i) j = atByte m (name i) j := by
    have := baseNat lt
    have := nameAddr lt (j := j) (by omega)
    exact eq.get _ _ (by omega) (by omega)
  have := n.len
  exact ⟨n.len,n.clean,fun j hj => (get j (by omega)).trans (n.bytes j hj),
    fun h => (get _ h).trans (n.last h)⟩

private theorem lenLoop {j : Nat} {s : View}
    (pc : s.pc = 0x207000) (d : Data s.ram) (lt : i < 256) (nm : NameBytes s.ram i xs)
    (ax : s.g 0 = num j) (src : s.g 7 = name i) (cnt : s.g 6 = 60)
    (le : j ≤ xs.length) (ok : j < 60) (P : Word → Prop) :
    ∃ t, Steps P s t ∧ t.pc = 0x207011 ∧ t.g 0 = num xs.length ∧ t.ram = s.ram ∧
      ∀ r, r ≠ 0 → t.g r = s.g r := by
  have adr : s.g 7 + (s.g 0 <<< 0) + 0 = name i + num j := by
    rw [src,ax,BitVec.shiftLeft_zero,addZero]
  have a := (Steps.refl P s).next i207000 pc (by
    change Readable s (s.g 7 + (s.g 0 <<< 0) + 0) 1
    rw [adr]; exact readChar d rfl (nameOk lt) (by omega))
  have b := a.next i207004 rfl rfl
  by_cases stop : j = xs.length
  · subst j
    have zero : memLoad s.ram (s.g 7 + (s.g 0 <<< 0) + 0) 8 = 0#8 := by rw [adr]; exact nm.last ok
    exact ⟨_,b,nextByEq zero,ax,rfl,fun _ _ => rfl⟩
  have ne : memLoad s.ram (s.g 7 + (s.g 0 <<< 0) + 0) 8 ≠ 0#8 := by
    rw [adr]; exact fun e => nm.clean _ (by omega : j < xs.length) ((nm.bytes j (by omega)).symm.trans e)
  have c := b.next i207006 (nextByNe ne) trivial
  have f := c.next i207009 rfl trivial
  have g := f.next i20700c rfl rfl
  let u := i20700c.step (i207009.step (i207006.step (i207004.step (i207000.step s))))
  have keep (r : Gpr) (h : r ≠ 0) : u.g r = s.g r := by
    change put s.g 0 _ r = _
    rw [put,ite_eq_right h]
  have inc : u.g 0 = num (j+1) := by change s.g 0+1 = _; rw [ax,num_inc]
  have branch : u.pc = if j+1 = 60 then 0x20700e else 0x207000 := by
    change (if !(condHolds 4 (cmpSpec (s.g 6) (u.g 0))) then 0x207000#64 else 0x20700e) = _
    rw [inc,cnt,condHolds_4,cmpSpec_ZF]
    have e : 60#64 = num (j+1) ↔ j+1 = 60 := by
      rw [eq_comm,←BitVec.toNat_inj,num_small (by omega)]; rfl
    simp [e]
  have := nm.len
  by_cases full : j+1 = 60
  · have z := g.next i20700e (branch.trans (ite_eq_left full)) trivial
    refine ⟨_,z,rfl,?_,rfl,?_⟩
    · change s.g 6 = _
      rw [cnt,show xs.length = 60 by omega]; rfl
    · intro r ne
      change put u.g 0 _ r = _
      rw [put,ite_eq_right ne,keep _ ne]
  obtain ⟨t,y,h,x,m',saved⟩ := lenLoop (s := u) (branch.trans (ite_eq_right full)) d lt nm
    inc src cnt (by omega) (by omega) P
  exact ⟨_,g.trans y,h,x,m',fun a na => (saved a na).trans (keep a na)⟩
termination_by xs.length-j

private theorem workCwd (w : Window m sp) (data : Data m) (ptr : x = sp-num 104) :
    Workspace m x := by
  have lo := w.lo
  have hi := w.hi
  have loc : x.toNat = sp.toNat-104 := by
    rw [ptr,sub_word_toNat (by change 104 ≤ sp.toNat; omega)]; rfl
  exact ⟨data,by omega,by omega,fun _ a b => w.stack _ (by omega) (by omega)⟩

private theorem pushSlot (w : Workspace m sp) (e : s.ram = m)
    (l : sp.toNat - 16 ≤ (s.g 4 - 8).toNat)
    (u : (s.g 4 - 8).toNat + 8 ≤ sp.toNat) : StackSlot s (locked (StackPart sp)) := by
  have z := w.push e l u
  have lo := w.low
  have hi := w.high
  refine ⟨z.cell,?_⟩
  intro i lt
  have := Pipes.small_add (a := s.g 4 - 8) (i := i) (by omega)
  refine ⟨⟨by omega,by omega⟩,fun hit => ?_⟩
  have : 0x1a00000 ≤ (s.g 4 - 8 + BitVec.ofNat 64 i).toNat := hit.1
  omega

private def pushPair (m : Ram) (sp bp ret : Word) := memStore (memStore m (sp-8) ret) (sp-8-8) bp

private theorem pushedTables (w : Workspace m sp) (bp ret : Word) :
    SameTables m (pushPair m sp bp ret) := by
  have lo := w.low
  have hi := w.high
  have e := sub8_toNat (a := sp) (by omega)
  have g := sub8_toNat (a := sp-8) (by omega)
  intro x hit
  have := hit.2
  unfold pushPair
  rw [memStore_getElem?_of_ne _ _ _ _ (by
    intro j hj he
    have := Pipes.small_add (a := sp-8-8) (i := j) (by omega); rw [he] at this; omega)]
  apply memStore_getElem?_of_ne
  intro j hj he
  have := Pipes.small_add (a := sp-8) (i := j) (by omega)
  rw [he] at this; omega

private theorem lengthCall (pc : s.pc = 0x204f1f) (w : Workspace s.ram (s.g 4))
    (src : s.g 7 = name i) (lt : i < 256) (nm : NameBytes s.ram i xs) (cnt : s.g 6 = 60) :
    ∃ t, Steps (StackPart (s.g 4)) s t ∧ t.pc = 0x204f24 ∧ t.g 0 = num xs.length ∧
      t.g 4 = s.g 4 ∧ t.g 5 = s.g 5 ∧ t.g 3 = s.g 3 ∧ t.g 12 = s.g 12 ∧
      t.g 13 = s.g 13 ∧ t.g 14 = s.g 14 ∧ t.g 15 = s.g 15 := by
  have lo := w.low
  have hi := w.high
  have e := sub8_toNat (a := s.g 4) (by omega)
  have f := sub8_toNat (a := s.g 4-8) (by omega)
  have a := Steps.refl (StackPart (s.g 4)) s
  have a1 := a.next i204f1f pc (pushSlot w rfl (by omega) (by omega))
  have a2 := a1.next i206ff0 rfl (pushSlot w.store rfl
    (by change _ ≤ (s.g 4-8-8).toNat; omega) (by change (s.g 4-8-8).toNat+8 ≤ _; omega))
  have a3 := a2.next i206ff1 rfl trivial
  have a4 := a3.next i206ff4 rfl trivial
  have a5 := a4.next i206ff6 rfl trivial
  have a6 := a5.next i206ff9 rfl rfl
  have a7 := a6.next i206ffb (by
    change (if ((s.g 6 &&& s.g 6) == 0) then 0x207011#64 else 0x206ffb) = _
    rw [cnt]; rfl) trivial
  let v := i206ffb.step (i206ff9.step (i206ff6.step (i206ff4.step (i206ff1.step
    (i206ff0.step (i204f1f.step s))))))
  let m := pushPair s.ram (s.g 4) (s.g 5) 0x204f24
  have ws : Workspace m (s.g 4) := w.store.store
  obtain ⟨t,z,atEnd,ax,mt,g⟩ := lenLoop (s := v) (j := 0) rfl ws.data lt
    (nm.move lt (pushedTables w _ _)) (by change ((s.g 0).setWidth 32 ^^^ (s.g 0).setWidth 32).setWidth 64 = num 0; simp [num]) src cnt (by omega) (by decide) (StackPart (s.g 4))
  have ptr : t.g 4 = s.g 4 - 8 - 8 := g 4 (by decide)
  have mt' : t.ram = m := mt
  have bp : memLoad t.ram (t.g 4) 64 = s.g 5 := by
    rw [mt',ptr]; exact memLoad_memStore _ _ (by decide) (by decide) _
  have top : t.g 4 + 8 = s.g 4 - 8 := by rw [ptr,BitVec.sub_add_cancel]
  have ret : memLoad t.ram (t.g 4 + 8) 64 = 0x204f24 := by
    rw [mt',top]
    unfold m pushPair
    rw [apart _ (by omega) (by omega) (by omega)]
    exact memLoad_memStore _ _ (by decide) (by decide) _
  have c : Cell t.ram (t.g 4) := by rw [mt',ptr]; exact ws.cell (by omega) (by omega)
  have d : Cell t.ram (t.g 4+8) := by rw [mt',top]; exact ws.cell (by omega) (by omega)
  have low : (memLoad t.ram (t.g 4 + 8) 64).toNat < 2^32 := by rw [ret]; decide
  have done : t.g 4 + 8 + 8 = s.g 4 := by rw [top,BitVec.sub_add_cancel]
  have first := (a7.trans z).next i207011 atEnd c
  have last := first.next i207012 rfl ⟨d,low⟩
  exact ⟨_,last,ret,ax,done,bp,g 3 (by decide),g 12 (by decide),g 13 (by decide),
    g 14 (by decide),g 15 (by decide)⟩

private theorem storeTables {v : BitVec n} (lo : 0x629300 ≤ x.toNat) (hi : x.toNat+n/8 ≤ 0x1600000) :
    SameTables m (memStore m x v) := by
  intro a ha
  apply memStore_getElem?_of_ne
  intro j hj eq
  have := Pipes.small_add (a := x) (i := j) (by omega)
  rw [eq] at this
  have := ha.2; omega

private theorem nameMoveLoop {s : View} {j : Nat} (pc : s.pc = 0x206e70)
    (d : Data s.ram) (lt : i < 256) (nm : NameBytes s.ram i xs)
    (ax : s.g 0 = dst) (src : s.g 6 = name i) (cnt : s.g 2 = num xs.length)
    (cx : s.g 1 = num j) (le : j < xs.length)
    (lo : 0x629300 ≤ dst.toNat) (hi : dst.toNat+xs.length ≤ 0x629400)
    (done : ∀ u < j, atByte s.ram dst u = keyByte xs u) :
    ∃ t, Steps (RangeMask dst xs.length) s t ∧ t.pc = 0x206e80 ∧
      ImageAt t.ram (linear dst) xs ∧ ∀ r, r ≠ 1 → r ≠ 7 → t.g r = s.g r := by
  have := nm.len
  have adr : s.g 6 + (s.g 1 <<< 0) + 0 = name i + num j := by
    rw [src,cx,BitVec.shiftLeft_zero,addZero]
  have toAdr : s.g 0 + (s.g 1 <<< 0) + 0 = dst + num j := by
    rw [ax,cx,BitVec.shiftLeft_zero,addZero]
  have pos := displaced dst j (by omega)
  let b := ((memLoad s.ram (s.g 6 + (s.g 1 <<< 0) + 0) 8).setWidth 32).setWidth 64
  have byte : b.setWidth 8 = keyByte xs j := by unfold b; rw [trimByte,adr]; exact nm.bytes j le
  have z := Steps.refl (RangeMask dst xs.length) s
  have a := z.next i206e70 pc (by
    change Readable _ (s.g 6 + (s.g 1 <<< 0) + 0) 1
    rw [adr]; exact readChar d rfl (nameOk lt) (by omega))
  have c := a.next i206e74 rfl (by
    change WritableBytes _ (s.g 0 + (s.g 1 <<< 0) + 0) 1 _
    rw [toAdr]
    exact dataWrite d rfl (by omega) (by omega) (fun _ l h => ⟨by omega,by omega⟩))
  have e := c.next i206e78 rfl trivial
  have f := e.next i206e7b rfl trivial
  have g := f.next i206e7e rfl rfl
  let v := i206e7e.step (i206e7b.step (i206e78.step (i206e74.step (i206e70.step s))))
  have mem : v.ram = memStore s.ram (dst+num j) (keyByte xs j) := by
    change memStore s.ram (s.g 0+(s.g 1 <<< 0)+0) (b.setWidth 8) = _
    rw [toAdr,byte]
  have keep (r : Gpr) (h : r ≠ 1) (k : r ≠ 7) : v.g r = s.g r := by
    change put (put s.g 7 b) 1 _ r = _
    rw [put,ite_eq_right h,put,ite_eq_right k]
  have inc : v.g 1 = num (j+1) := by change s.g 1+1 = _; rw [cx,num_inc]
  have branch : v.pc = if j+1 = xs.length then 0x206e80 else 0x206e70 := by
    change (if !(condHolds 4 (cmpSpec (s.g 2) (v.g 1))) then 0x206e70#64 else 0x206e80) = _
    rw [inc,cnt,condHolds_4,cmpSpec_ZF]
    have eq : num xs.length = num (j+1) ↔ j+1 = xs.length := by
      rw [eq_comm,←BitVec.toNat_inj,num_small (by omega),num_small (by omega)]
    simp [eq]
  have more : ∀ x < j+1, atByte v.ram dst x = keyByte xs x := by
    rw [mem]; exact copyPrefix le done rfl (by omega)
  by_cases full : j+1 = xs.length
  · rw [full] at more
    exact ⟨_,g,branch.trans (ite_eq_left full),more,keep⟩
  have nm' : NameBytes v.ram i xs := by
    rw [mem]; exact nm.move lt (storeTables (by omega) (by omega))
  obtain ⟨t,z,h,img,saved⟩ := nameMoveLoop (s := v) (branch.trans (ite_eq_right full))
    d.store lt nm' ax src cnt inc (by omega) lo hi more
  exact ⟨_,g.trans z,h,img,fun r a b => (saved r a b).trans (keep r a b)⟩
termination_by xs.length-j

private def NameMove (sp dst : Word) (n : Nat) (x : Word) := StackPart sp x ∨ RangeMask dst n x

private theorem nameMoveCall (pc : s.pc = 0x204f46) (w : Workspace s.ram (s.g 4))
    (src : s.g 6 = name i) (lt : i < 256) (nm : NameBytes s.ram i xs)
    (ax : s.g 7 = dst) (cnt : s.g 2 = num xs.length)
    (lo : 0x629300 ≤ dst.toNat) (hi : dst.toNat+xs.length ≤ 0x629400) (real : Realized s) :
    ∃ t, Steps (NameMove (s.g 4) dst xs.length) s t ∧ t.pc = 0x204f4b ∧
      t.g 4 = s.g 4 ∧ t.g 5 = s.g 5 ∧ t.g 3 = s.g 3 ∧ t.g 12 = s.g 12 ∧
      t.g 14 = s.g 14 ∧ t.g 15 = s.g 15 ∧ ImageAt t.ram (linear dst) xs := by
  have l := w.low
  have h := w.high
  have e := sub8_toNat (a := s.g 4) (by omega)
  have f := sub8_toNat (a := s.g 4-8) (by omega)
  have a := Steps.refl (StackPart (s.g 4)) s
  have a1 := a.next i204f46 pc (pushSlot w rfl (by omega) (by omega))
  have a2 := a1.next i206e60 rfl (pushSlot w.store rfl
    (by change _ ≤ (s.g 4-8-8).toNat; omega) (by change (s.g 4-8-8).toNat+8 ≤ _; omega))
  have a3 := a2.next i206e61 rfl trivial
  have a4 := a3.next i206e64 rfl trivial
  have a5 := a4.next i206e67 rfl trivial
  have a6 := a5.next i206e6a rfl rfl
  let v := i206e6a.step (i206e67.step (i206e64.step (i206e61.step
    (i206e60.step (i204f46.step s)))))
  let m := pushPair s.ram (s.g 4) (s.g 5) 0x204f4b
  have ws : Workspace m (s.g 4) := w.store.store
  have br : v.pc = if xs.length = 0 then 0x206e80 else 0x206e6c := by
    change (if ((s.g 2 &&& s.g 2) == 0) then 0x206e80#64 else 0x206e6c) = _
    have := nm.len
    have eq : num xs.length = 0#64 ↔ xs.length = 0 := by
      rw [←BitVec.toNat_inj,num_small (by omega)]; rfl
    rw [cnt]; simp [eq]
  have loop : ∃ t, Steps (RangeMask dst xs.length) v t ∧ t.pc = 0x206e80 ∧
      ImageAt t.ram (linear dst) xs ∧ ∀ r, r ≠ 1 → r ≠ 7 → t.g r = v.g r := by
    by_cases nil : xs.length = 0
    · exact ⟨v,.refl _ _,br.trans (ite_eq_left nil),fun _ h => by omega,fun _ _ _ => rfl⟩
    have b := (Steps.refl (RangeMask dst xs.length) v).next i206e6c (br.trans (ite_eq_right nil)) trivial
    have c := b.next i206e6e rfl trivial
    obtain ⟨t,y,p,img,keep⟩ := nameMoveLoop (s := i206e6e.step (i206e6c.step v)) (j := 0)
      rfl ws.data lt (nm.move lt (pushedTables w _ _)) ax src cnt (by
        change ((v.g 1).setWidth 32 ^^^ (v.g 1).setWidth 32).setWidth 64 = num 0
        simp [num]) (by omega) lo hi (by intro i h; omega)
    refine ⟨_,c.trans y,p,img,?_⟩
    intro r a b
    rw [keep r a b]
    change put v.g 1 _ r = _
    rw [put,ite_eq_right a]
  obtain ⟨t,z,atEnd,img,g⟩ := loop
  have eff := effect (effect real a6).real z
  have ptr : t.g 4 = s.g 4 - 8 - 8 := g 4 (by decide) (by decide)
  have top : t.g 4 + 8 = s.g 4 - 8 := by rw [ptr,BitVec.sub_add_cancel]
  have eq (x : Word) (l : 0x1200000 ≤ x.toNat) (h : x.toNat+8 ≤ 0x1600000) :
      memLoad t.ram x 64 = memLoad m x 64 :=
    eff.load _ _ h (fun _ a b hit => by unfold RangeMask at hit; omega)
  have bp : memLoad t.ram (t.g 4) 64 = s.g 5 := by
    rw [ptr,eq _ (by omega) (by omega)]; exact memLoad_memStore _ _ (by decide) (by decide) _
  have ret : memLoad t.ram (t.g 4 + 8) 64 = 0x204f4b := by
    rw [top,eq _ (by omega) (by omega)]
    unfold m pushPair
    rw [apart _ (by omega) (by omega) (by omega)]
    exact memLoad_memStore _ _ (by decide) (by decide) _
  have wt : Workspace t.ram (s.g 4) := ⟨fun _ a b => eff.live _ (by omega) (ws.data _ a b),
    l,h,fun _ a b => eff.live _ (by omega) (ws.stack _ a b)⟩
  have c : Cell t.ram (t.g 4) := by rw [ptr]; exact wt.cell (by omega) (by omega)
  have d : Cell t.ram (t.g 4+8) := by rw [top]; exact wt.cell (by omega) (by omega)
  have low : (memLoad t.ram (t.g 4 + 8) 64).toNat < 2^32 := by rw [ret]; decide
  have done : t.g 4 + 8 + 8 = s.g 4 := by rw [top,BitVec.sub_add_cancel]
  have first := z.next i206e80 atEnd c
  have last := first.next i206e81 rfl ⟨d,low⟩
  exact ⟨_,(a6.weaken (fun _ h => Or.inl h)).trans (last.weaken (fun _ h => Or.inr h)),
    ret,done,bp,g 3 (by decide) (by decide),g 12 (by decide) (by decide),
    g 14 (by decide) (by decide),g 15 (by decide) (by decide),img⟩

private def CwdMod (sp : Word) (x : Word) :=
  (StackPart sp x ∧ (x.toNat < sp.toNat-88 ∨ sp.toNat-64 ≤ x.toNat)) ∨ pathBuffers x

private theorem cwdSlot (w : Window m sp) (b : bp = sp-8)
    (j : Nat) (off : y = -num j) (le : n ≤ j) (hi : j ≤ 200)
    (ok : j ≤ 56 ∨ 80+n ≤ j) (eq : s.ram = m) :
    WritableBytes s (bp+y) n (locked (CwdMod sp)) := by
  have := w.lo
  have := slotNat w b j hi off
  exact writeArea (frameArea w b j off le hi) eq (fun _ h => by
    unfold RangeMask at h; exact .inl ⟨⟨by omega,by omega⟩,by omega⟩)

private theorem cwdWiden (sp x : Word) (h : CwdMod sp x) : CallerWrites sp x :=
  h.imp_left And.left

private theorem cwdStack (w : Window m sp) (ptr : a = sp-num 104) (x : Word)
    (h : StackPart a x) : CwdMod sp x := by
  have := w.lo
  have v : a.toNat = sp.toNat-104 := by rw [ptr,sub_word_toNat (by change 104 ≤ sp.toNat; omega)]; rfl
  have := h.2
  exact .inl ⟨⟨h.1,by omega⟩,.inl (by omega)⟩

private theorem Effect.data (f : Effect P s t) (d : Data s.ram) : Data t.ram :=
  fun _ a b => f.live _ (by omega) (d _ a b)

private theorem Effect.window (f : Effect P s t) (w : Window s.ram sp) : Window t.ram sp :=
  ⟨w.lo,w.hi,fun _ a b => f.live _ (by have := w.hi; omega) (w.stack _ a b)⟩

private theorem Effect.tables (f : Effect P s t) (same : SameTables m s.ram)
    (off : ∀ x, P x → 0x629300 ≤ x.toNat) : SameTables m t.ram := by
  intro x hit
  have := hit.2
  exact (f.frame _ (by omega) (fun h => by have := off x h; omega)).trans (same x hit)

private theorem cwdOff (w : Window m sp) (x : Word) (hit : CwdMod sp x) : 0x629300 ≤ x.toNat := by
  have := outside w x (cwdWiden sp x hit)
  omega

private structure CwdState (m : Ram) (sp : Word) (s : View) : Prop where
  real : Realized s
  w : Window s.ram sp
  data : Data s.ram
  same : SameTables m s.ram
  ptr : s.g 4 = sp-num 104
  bp : s.g 5 = sp-8

private theorem CwdState.move (c : CwdState m sp s) (z : Steps (CwdMod sp) s t)
    (ptr : t.g 4 = s.g 4) (bp : t.g 5 = s.g 5) : CwdState m sp t := by
  have f := effect c.real z
  exact ⟨f.real,f.window c.w,f.data c.data,f.tables c.same (cwdOff c.w),ptr.trans c.ptr,bp.trans c.bp⟩

private theorem CwdState.loc (c : CwdState m sp s) : (s.g 4).toNat = sp.toNat-104 := by
  have := c.w.lo
  rw [c.ptr,sub_word_toNat (by change 104 ≤ sp.toNat; omega)]; rfl

private def PathPos (n : Nat) := pathA + num n

private theorem pathNat (le : n ≤ 256) : (PathPos n).toNat = 0x629300+n := by
  have v : pathA.toNat = 0x629300 := rfl
  unfold PathPos
  rw [displaced _ _ (by omega),v]

private theorem pathStep (n j : Nat) : PathPos n + num j = PathPos (n+j) := by
  unfold PathPos
  rw [BitVec.add_assoc,num_add]

private def Suffix (m : Ram) (n : Nat) (xs : Spec.Bytes) :=
  n+xs.length = 256 ∧ ImageAt m (linear (PathPos n)) xs

private theorem Suffix.after (a : Suffix s.ram n xs) (f : Effect P s t)
    (off : ∀ x, P x → x.toNat < 0x629300+n ∨ 0x629400 ≤ x.toNat) :
    Suffix t.ram n xs := by
  refine ⟨a.1,?_⟩
  intro j lt
  have := a.1
  have loc : (linear (PathPos n) j).toNat = 0x629300+(n+j) := by
    rw [linear,pathStep,pathNat (by omega)]
  exact (byteEq (f.frame _ (by omega) (fun h => by have := off _ h; omega))).trans (a.2 j lt)

private theorem Suffix.cons {b : Byte} (a : Suffix m (n+1) xs) :
    Suffix (memStore m (PathPos n) b) n (b :: xs) := by
  have := a.1
  have p := pathNat (n := n) (by omega)
  refine ⟨by simp; omega,?_⟩
  intro j lt
  cases j with
  | zero =>
    rw [linear,show PathPos n + num 0 = PathPos n from BitVec.add_zero _]
    exact memLoad_memStore _ _ (by decide) (by decide) _
  | succ j =>
    have bound : j < xs.length := Nat.lt_of_succ_lt_succ lt
    have loc : (linear (PathPos n) (j+1)).toNat = 0x629300+(n+(j+1)) := by
      rw [linear,pathStep,pathNat (by omega)]
    rw [apart _ (by omega) (by omega) (by omega)]
    have e : linear (PathPos n) (j+1) = linear (PathPos (n+1)) j := by
      rw [linear,pathStep,linear,pathStep,show n+(j+1) = n+1+j by omega]
    rw [e]; exact a.2 _ bound

private theorem Suffix.prepend {ys : Spec.Bytes} (a : Suffix m (n+ys.length) xs)
    (h : ImageAt m (linear (PathPos n)) ys) : Suffix m n (ys ++ xs) := by
  have := a.1
  refine ⟨by rw [List.length_append]; omega,?_⟩
  intro j hj
  rw [List.length_append] at hj
  by_cases lt : j < ys.length
  · rw [h j lt,keyByte,keyByte,List.getElem?_append_left lt]
  have e : linear (PathPos n) j = linear (PathPos (n+ys.length)) (j-ys.length) := by
    rw [linear,pathStep,linear,pathStep,show n+ys.length+(j-ys.length) = n+j by omega]
  rw [e,a.2 _ (by omega),keyByte,keyByte,List.getElem?_append_right (by omega)]

private theorem Suffix.stack {v : BitVec i} (a : Suffix m n xs)
    (lo : 0x1200000 ≤ x.toNat) (hi : x.toNat+i/8 ≤ 0x1600000) :
    Suffix (memStore m x v) n xs := by
  refine ⟨a.1,?_⟩
  intro j lt
  have := a.1
  have loc : (linear (PathPos n) j).toNat = 0x629300+(n+j) := by
    rw [linear,pathStep,pathNat (by omega)]
  rw [apart _ hi (by omega) (by omega),a.2 _ lt]

private theorem mkSize {x y : Word} {j n : Nat} (a : x = num j) (b : y = num n)
    (l : j ≤ 256) (u : n ≤ 256) :
    condHolds 7 (cmpSpec x y) = decide (n < j) := by
  rw [cmpSpec_ja,a,b,num_small (by omega),num_small (by omega)]

private theorem wcLess {j n : Nat} (le : j ≤ n) (_hi : n ≤ 256) :
    num n - num j = num (n-j) := by
  have h : num n = num (n-j) + num j := by rw [num_add,Nat.sub_add_cancel le]
  rw [h,BitVec.add_sub_cancel]

private structure CwdHead (m : Ram) (sp : Word) (i n : Nat) (s : View) : Prop
    extends CwdState m sp s where
  pc : s.pc = if n < (nodeName m i).length+1 then 0x204f67 else 0x204f30
  ax : s.g 0 = num (nodeName m i).length
  need : s.g 12 = num ((nodeName m i).length+1)
  src : s.g 13 = name i
  room : s.g 14 = num n
  zero : (s.g 3).setWidth 8 = 0
  field : memLoad s.ram (s.g 5+0xffffffffffffffa8) 64 = strideAt (num i)

private theorem cwdLengthArgs (c : CwdState m sp s) (pc : s.pc = 0x204f00) (lt : i < 256)
    (cur : s.g 1 = num i) (suf : Suffix s.ram n xs) :
    ∃ v, Steps (CwdMod sp) s v ∧ CwdState m sp v ∧ v.pc = 0x204f1f ∧ v.g 7 = name i ∧ v.g 13 = name i ∧
      v.g 6 = 60 ∧ v.g 4 = s.g 4 ∧ v.g 5 = s.g 5 ∧ v.g 3 = s.g 3 ∧
      v.g 14 = s.g 14 ∧ v.g 15 = s.g 15 ∧
      memLoad v.ram (v.g 5+0xffffffffffffffa8) 64 = strideAt (num i) ∧ Suffix v.ram n xs := by
  have lo := c.w.lo
  have hi := c.w.hi
  have pos := c.loc
  have a := (Steps.refl (CwdMod sp) s).next i204f00 pc trivial
  have b := a.next i204f02 rfl trivial
  have d := b.next i204f09 rfl (cwdSlot c.w c.bp 88 (by decide) (by decide) (by decide) (by decide) rfl)
  have e := d.next i204f0d rfl trivial
  have f := e.next i204f14 rfl trivial
  have g := f.next i204f19 rfl trivial
  have h := g.next i204f1c rfl trivial
  let u := i204f09.step (i204f02.step (i204f00.step s))
  let v := i204f1c.step (i204f19.step (i204f14.step (i204f0d.step u)))
  have cv : CwdState m sp v := c.move h rfl rfl
  have loc := slotNat c.w c.bp 88 (by decide) (y := 0xffffffffffffffa8) (by decide)
  have rax : u.g 0 = strideAt (num i) := congrArg strideAt
    ((congrArg (fun a : Word => (a.setWidth 32).setWidth 64) cur).trans (trimIndex lt))

  have moves (addr : Word) (eq : addr = name i) :
      let t := i204f1c.step (i204f19.step (i204f14.step (u.set 0x204f14 13 addr)))
      t.g 7 = name i ∧ t.g 13 = name i := ⟨eq, eq⟩
  have src := moves (u.g 0 + 0x222b08)
    ((congrArg (· + 0x222b08) rax).trans (addField (slotAddr lt rfl) 40 (by decide)))
  let off := strideAt (((s.g 1).setWidth 32).setWidth 64)
  have saved : memLoad (memStore s.ram (s.g 5+0xffffffffffffffa8) off)
      (s.g 5+0xffffffffffffffa8) 64 = strideAt (num i) :=
    (memLoad_memStore s.ram (s.g 5+0xffffffffffffffa8) (by decide) (by decide) off).trans rax
  have suf' : Suffix v.ram n xs := suf.stack (v := off) (x := s.g 5+0xffffffffffffffa8) (by omega) (by omega)
  exact ⟨v,h,cv,rfl,src.1,src.2,rfl,rfl,rfl,rfl,rfl,rfl,saved,suf'⟩

private theorem cwdHead (c : CwdState m sp s) (pc : s.pc = 0x204f00) (lt : i < 256)
    (cur : s.g 1 = num i) (room : s.g 14 = num n) (z : (s.g 3).setWidth 8 = 0)
    (suf : Suffix s.ram n xs) :
    ∃ t, Steps (CwdMod sp) s t ∧ CwdHead m sp i n t ∧ t.g 15 = s.g 15 ∧ Suffix t.ram n xs := by
  have lo := c.w.lo
  have hi := c.w.hi
  obtain ⟨v,h,cv,pcV,src,keptSrc,count,v4,v5,v3,v14,v15,saved,suf'⟩ := cwdLengthArgs c pc lt cur suf
  obtain ⟨t,y,atEnd,ax,ptr,bp,r3,_,r13,r14,r15⟩ := lengthCall (s := v) pcV
    (workCwd cv.w cv.data cv.ptr) src lt ((inodeName m i).move lt cv.same) count
  have zz := h.trans (y.weaken (cwdStack cv.w cv.ptr))
  have eff := effect cv.real y
  have k := zz.next i204f24 atEnd trivial
  have l := k.next i204f27 rfl trivial
  have p := l.next i204f2b rfl trivial
  have q := p.next i204f2e rfl rfl
  have need : t.g 0+1 = num ((nodeName m i).length+1) := by rw [ax,num_inc]
  have rt : t.g 14 = num n := r14.trans (v14.trans room)
  have len := name_length m i
  have := suf.1
  refine ⟨_,q,⟨c.move q (ptr.trans v4) (bp.trans v5),?_,ax,need,r13.trans keptSrc,rt,?_,?_⟩,r15.trans v15,
    suf'.after (t := t) eff (fun _ h => .inr (Nat.le_trans (by decide) h.1))⟩
  · change (if condHolds 7 (cmpSpec (t.g 0+1) (t.g 14)) then 0x204f67#64 else 0x204f30) = _
    rw [mkSize need rt (by omega) (by omega)]; simp only [decide_eq_true_eq]; rfl
  · exact (congrArg (BitVec.setWidth 8) (r3.trans v3)).trans z
  · have pos' : (v.g 4).toNat = sp.toNat-104 := cv.loc
    have loc' := slotNat cv.w cv.bp 88 (by decide) (y := 0xffffffffffffffa8) (by decide)
    change memLoad t.ram (t.g 5+0xffffffffffffffa8) 64 = _
    rw [bp,eff.load _ _ (by omega) (fun _ a b h => by have := h.2; omega),saved]

private theorem pathWrite (data : Data s.ram) (e : x = PathPos n) (l : n < 256) :
    WritableBytes s x 1 (locked (CwdMod sp)) := by
  have eq : x.toNat = 0x629300 + n := by rw [e,pathNat (by omega)]
  apply dataWrite data rfl (by omega) (by omega)
  intro a lo hi
  exact .inr (.inl (by change 0x629300 ≤ a.toNat ∧ a.toNat < 0x629300+256; omega))

private theorem moveAllowed (c : CwdState m sp s) (lo : 0x629300 ≤ dst.toNat)
    (hi : dst.toNat+n ≤ 0x629400) (x : Word) (h : NameMove (s.g 4) dst n x) :
    CwdMod sp x := by
  rcases h with st|hit
  · exact cwdStack c.w c.ptr x st
  unfold RangeMask at hit
  exact .inr (.inl (by change 0x629300 ≤ x.toNat ∧ x.toNat < 0x629300+256; omega))

private structure Ascended (m : Ram) (sp : Word) (i n a : Nat) (s : View) : Prop
    extends CwdState m sp s where
  pc : s.pc = 0x204f67
  cur : s.g 1 = num (up m i)
  room : s.g 14 = num n
  need : s.g 12 = num ((nodeName m i).length+1)
  saved : memLoad s.ram (s.g 5+0xffffffffffffffc8) 64 = num a

private theorem fieldParent (h : SameTables m m') (lt : i < 256) (eq : x = strideAt (num i)) :
    (memLoad m' (x+0x222af8) 32).setWidth 64 = num (up m i) := by
  have adr : x+0x222af8 = base i+24 := by rw [eq]; exact addField (slotAddr lt rfl) 24 (by decide)
  have pa : memLoad m' (base i+24) 32 = Spec.parent m i := h.node lt 24 32 (by decide)
  rw [adr,pa]
  unfold up num
  rw [BitVec.ofNat_toNat]

private theorem cwdAscend (c : CwdHead m sp i n s) (lt : i < 256) (suf : Suffix s.ram n xs)
    (fits : (nodeName m i).length+1 ≤ n) :
    ∃ a t, a+(nodeName m i).length+1 = n ∧ Steps (CwdMod sp) s t ∧
      Ascended m sp i n a t ∧ t.g 15 = s.g 15 ∧ Suffix t.ram a (0x2f :: (nodeName m i ++ xs)) := by
  let a := n-((nodeName m i).length+1)
  have fit := suf.1
  have space : a+(nodeName m i).length+1 = n := by unfold a; omega
  have pos := pathNat (n := a+1) (by omega)
  have len := name_length m i
  have lo := c.w.lo
  have hi := c.w.hi
  have sl := slotNat c.w c.bp 41 (by decide) (y := 0xffffffffffffffd7) (by decide)
  have pre := Steps.refl (CwdMod sp) s
  have b := pre.next i204f30 (c.pc.trans (ite_eq_right (by omega))) (cwdSlot c.w c.bp 41
    (by decide) (by decide) (by decide) (by decide) rfl)
  have d := b.next i204f33 rfl trivial
  have e := d.next i204f36 rfl trivial
  have f := e.next i204f39 rfl trivial
  have g := f.next i204f40 rfl trivial
  have h := g.next i204f43 rfl trivial
  let v := i204f43.step (i204f40.step (i204f39.step (i204f36.step (i204f33.step (i204f30.step s)))))
  have cv : CwdState m sp v := c.toCwdState.move h rfl rfl
  have suf' : Suffix v.ram n xs := suf.stack (by omega) (by omega)
  have dest : v.g 3 = num (a+1) := by
    change s.g 14 - s.g 0 = _
    rw [c.room,c.ax,wcLess (by omega) (by omega),show n-(nodeName m i).length = a+1 by omega]
  have target : v.g 7 = PathPos (a+1) := by
    change v.g 3 + 0x629300 = _
    rw [dest,BitVec.add_comm]; rfl
  have ll : 0x629300 ≤ (PathPos (a+1)).toNat := by omega
  have ul : (PathPos (a+1)).toNat+(nodeName m i).length ≤ 0x629400 := by omega
  obtain ⟨u,move,pc,ptr,bp,r3,r12,r14,r15,img⟩ := nameMoveCall (s := v) rfl
    (workCwd cv.w cv.data cv.ptr) c.src lt ((inodeName m i).move lt cv.same) target c.ax ll ul cv.real
  have mv := move.weaken (moveAllowed cv ll ul)
  have cu := cv.move mv ptr bp
  have s3 := r3.trans dest
  have eff := effect cv.real move
  have rest := suf'.after eff (by
    rintro x (hit|hit)
    · have := hit.1; omega
    unfold RangeMask at hit; omega)
  have prep : Suffix u.ram (a+1) (nodeName m i ++ xs) :=
    Suffix.prepend (by rw [show a+1+(nodeName m i).length = n by omega]; exact rest) img
  have addr : u.g 3 + 0x6292ff = PathPos a := by
    rw [s3,←num_inc,BitVec.add_assoc,BitVec.add_comm (num a)]
    rfl
  have prev : u.g 3 - 1 = num a := by rw [s3,←num_inc,BitVec.add_sub_cancel]
  have m0 := h.trans mv
  have m1 := m0.next i204f4b pc (pathWrite cu.data addr (by omega))
  have m2 := m1.next i204f52 rfl trivial
  have m3 := m2.next i204f55 rfl (cwdSlot (storeWindow cu.w) cu.bp 56 (by decide)
    (by decide) (by decide) (by decide) rfl)
  let r := i204f55.step (i204f52.step (i204f4b.step u))
  have cr : CwdState m sp r := c.toCwdState.move m3 ptr bp
  have adr := slotNat cu.w cu.bp 56 (by decide) (y := 0xffffffffffffffc8) (by decide)
  have out : Suffix r.ram a (0x2f :: (nodeName m i ++ xs)) := by
    change Suffix (memStore (memStore u.ram (u.g 3 + 0x6292ff) (0x2f#8))
      (u.g 5+0xffffffffffffffc8) (u.g 3-1)) _ _
    rw [addr]
    exact (Suffix.cons prep).stack (by omega) (by omega)
  have save : memLoad r.ram (r.g 5+0xffffffffffffffc8) 64 = num a :=
    (memLoad_memStore _ _ (by decide) (by decide) _).trans prev
  have spill : memLoad r.ram (r.g 5+0xffffffffffffffa8) 64 = strideAt (num i) := by
    have sl := slotNat c.w c.bp 88 (by decide) (y := 0xffffffffffffffa8) (by decide)
    have same : u.g 5 = s.g 5 := bp
    have loc := cv.loc
    have pl : (u.g 3 + 0x6292ff).toNat = 0x629300+a := by rw [addr,pathNat (by omega)]
    change memLoad (memStore (memStore u.ram (u.g 3+0x6292ff) (0x2f#8)) (u.g 5+0xffffffffffffffc8)
      (u.g 3-1)) (u.g 5+0xffffffffffffffa8) 64 = _
    rw [same] at adr ⊢
    rw [apart _ (by omega) (by omega) (by omega),apart _ (by omega) (by omega) (by omega),
      eff.load _ _ (by omega) (by
        rintro x ha hb (st|hit)
        · have := st.2; omega
        unfold RangeMask at hit; omega)]
    change memLoad (memStore s.ram (s.g 5+0xffffffffffffffd7) ((s.g 3).setWidth 8))
      (s.g 5+0xffffffffffffffa8) 64 = _
    rw [apart _ (by omega) (by omega) (by omega),c.field]
  have m4 := m3.next i204f59 rfl (areaRead (frameArea cr.w cr.bp 41 (by decide) (by decide) (by decide)) rfl)
  have m5 := m4.next i204f5d rfl (areaRead (frameArea cr.w cr.bp 88 (by decide) (by decide) (by decide)) rfl)
  let field := memLoad r.ram (r.g 5+0xffffffffffffffa8) 64
  have loc : field+0x222af8 = base i+24 := by unfold field; rw [spill]; exact addField (slotAddr lt rfl) 24 (by decide)
  have m6 := m5.next i204f61 rfl (by
    change Readable _ (field+0x222af8) 4
    rw [loc,←(minusField i).2.2]; exact parentRead cr.data rfl lt)
  exact ⟨a,_,space,m6,⟨c.toCwdState.move m6 ptr bp,rfl,fieldParent cr.same lt spill,
    r14.trans c.room,r12.trans c.need,save⟩,r15,out⟩

private def BuiltCwd (sp : Word) (xs : Spec.Bytes) (s : View) : Prop :=
  s.pc = 0x204fa6 ∧ s.g 4 = sp-num 104 ∧ s.g 5 = sp-8 ∧
    if xs.length ≤ 256 then
      (s.g 3).setWidth 8 = 1 ∧
      memLoad s.ram (s.g 5+0xffffffffffffffc8) 64 = num (256-xs.length) ∧
      Suffix s.ram (256-xs.length) xs
    else (s.g 3).setWidth 8 = 0

private theorem testIndex (lt : i < 256) (cur : x = num i) :
    (((x.setWidth 32) &&& (x.setWidth 32)) == 0) = decide (i = 0) := by
  rw [cur,narrowIndex lt,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]
  rw [BitVec.and_self,←BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rfl

private theorem decIndex {fuel : Nat} (hi : fuel ≤ 256) (lo : 1 < fuel) (eq : x = num fuel) :
    ((x.setWidth 32)-1).setWidth 64 = num (fuel-1) ∧ x.setWidth 32 - 1 ≠ 0 := by
  have e : x.setWidth 32 - 1 = BitVec.ofNat 32 (fuel-1) := by
    have p : x.setWidth 32 = BitVec.ofNat 32 (fuel-1) + 1 := by
      rw [eq]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth,num_small (by omega),BitVec.toNat_add,BitVec.toNat_ofNat]
      change _ = (_ + 1) % _
      omega
    rw [p,BitVec.add_sub_cancel]
  rw [e]
  refine ⟨slotWord32 (by omega),?_⟩
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at this
  change fuel-1 = 0 at this; omega

private theorem rootPath (path : ParentPath m i xs) (eq : i = 0) : xs = [] := by
  subst i
  cases path with
  | root => rfl
  | step _ ne _ => exact False.elim (ne rfl)

private theorem cwdWalk {path : Spec.Bytes} {fuel : Nat} (tree : Tree m) (chain : ParentPath m i path)
    (ne : i ≠ 0) (c : CwdState m sp s) (pc : s.pc = 0x204f00)
    (cur : s.g 1 = num i) (room : s.g 14 = num n) (z : (s.g 3).setWidth 8 = 0)
    (suf : Suffix s.ram n xs) (count : s.g 15 = num fuel) (le : n < fuel) (hi : fuel ≤ 256) :
    ∃ t, Steps (CwdMod sp) s t ∧ BuiltCwd sp (path ++ xs) t := by
  induction chain generalizing s n xs fuel with
  | root => exact False.elim (ne rfl)
  | @step i path lt _ tail ih =>
    obtain ⟨u,h,head,r15,rest⟩ := cwdHead c pc lt cur room z suf
    have len := name_length m i
    have fit := suf.1
    have cmp := mkSize head.need head.room (by omega) (by omega)
    by_cases over : n < (nodeName m i).length+1
    · have a := h.next i204f67 (head.pc.trans (ite_eq_left over)) trivial
      have b := a.next i204f6a rfl rfl
      have bad : 256 < (path ++ [0x2f] ++ nodeName m i ++ xs).length := by
        simp only [List.length_append,List.length_cons,List.length_nil]; omega
      refine ⟨_,b,?_,head.ptr,head.bp,?_⟩
      · change (if condHolds 7 (cmpSpec (u.g 12) (u.g 14)) then 0x204fa6#64 else 0x204f6c) = _
        rw [cmp,decide_eq_true over]; rfl
      · rw [ite_eq_right (Nat.not_le_of_gt bad)]; exact head.zero
    obtain ⟨a,v,space,asc,after,keep,out⟩ := cwdAscend head lt rest (by omega)
    have sc := mkSize after.need after.room (by omega) (by omega)
    have a1 := (h.trans asc).next i204f67 after.pc trivial
    have a2 := a1.next i204f6a rfl rfl
    have a3 := a2.next i204f6c (by
      change (if condHolds 7 (cmpSpec (v.g 12) (v.g 14)) then 0x204fa6#64 else 0x204f6c) = _
      rw [sc,decide_eq_false over]; rfl) trivial
    have a4 := a3.next i204f6e rfl rfl
    have a5 := a4.next i204f71 rfl rfl
    have test := testIndex (tree.bound i lt) after.cur
    have split : (path ++ [0x2f] ++ nodeName m i ++ xs) = path ++ 0x2f :: (nodeName m i ++ xs) := by simp
    rw [split]
    by_cases root : up m i = 0
    · rw [rootPath tail root,List.nil_append]
      have ans := out.1
      refine ⟨_,a5,?_,after.ptr,after.bp,?_⟩
      · change (if (((v.g 1).setWidth 32 &&& (v.g 1).setWidth 32) == 0) then 0x204fa6#64 else 0x204f73) = _
        rw [test,decide_eq_true root]; rfl
      · rw [ite_eq_left (by omega),show 256-(0x2f :: (nodeName m i ++ xs)).length = a by omega]
        refine ⟨?_,after.saved,out⟩
        change (mergeGPR 8 (if (((v.g 1).setWidth 32 &&& (v.g 1).setWidth 32) == 0)
          then 1#8 else 0#8) (v.g 3)).setWidth 8 = _
        rw [lowByte,test,decide_eq_true root]; rfl
    have a6 := a5.next i204f73 (by
      change (if (((v.g 1).setWidth 32 &&& (v.g 1).setWidth 32) == 0) then 0x204fa6#64 else 0x204f73) = _
      rw [test,decide_eq_false root]; rfl)
      (areaRead (frameArea after.w after.bp 56 (by decide) (by decide) (by decide)) rfl)
    have a7 := a6.next i204f77 rfl trivial
    have a8 := a7.next i204f7a rfl rfl
    let t := i204f7a.step (i204f77.step (i204f73.step (i204f71.step (i204f6e.step
      (i204f6c.step (i204f6a.step (i204f67.step v)))))))
    have c' : CwdState m sp t := c.move a8 (after.ptr.trans c.ptr.symm) (after.bp.trans c.bp.symm)
    have dec := decIndex hi (by omega) (keep.trans (r15.trans count))
    have pc' : t.pc = 0x204f00 := by
      change (if !(((v.g 15).setWidth 32-1) == 0) then 0x204f00#64 else 0x204f7c) = _
      rw [beq_eq_false_iff_ne.mpr dec.2]; rfl
    have zero : (t.g 3).setWidth 8 = 0 := by
      change (mergeGPR 8 (if (((v.g 1).setWidth 32 &&& (v.g 1).setWidth 32) == 0)
        then 1#8 else 0#8) (v.g 3)).setWidth 8 = _
      rw [lowByte,test,decide_eq_false root]; rfl
    obtain ⟨t',y,res⟩ := ih root c' pc' after.cur after.saved zero out dec.1 (by omega) (by omega)
    exact ⟨_,a8.trans y,res⟩

private structure CwdArgs (m : Ram) (bp proc buf cap : Word) : Prop where
  size : memLoad m (bp+0xffffffffffffffc0) 64 = cap
  procPtr : memLoad m (bp+0xffffffffffffffb8) 64 = proc
  userPtr : memLoad m (bp+0xffffffffffffffb0) 64 = buf

private theorem saveCwd {proc cap : Word} (w : Window m sp) (b : bp = sp-8) (v : Word) :
    let r := memStore m (bp+0xffffffffffffffc0) cap
    let r := memStore r (bp+0xffffffffffffffb8) proc
    let r := memStore r (bp+0xffffffffffffffb0) buf
    CwdArgs (memStore r (bp+0xffffffffffffffc8) v) bp proc buf cap := by
  have := w.lo
  have := w.hi
  have := slotNat w b 64 (by decide) (y := 0xffffffffffffffc0) (by decide)
  have := slotNat w b 72 (by decide) (y := 0xffffffffffffffb8) (by decide)
  have := slotNat w b 80 (by decide) (y := 0xffffffffffffffb0) (by decide)
  have := slotNat w b 56 (by decide) (y := 0xffffffffffffffc8) (by decide)
  constructor
  all_goals
    repeat rw [apart _ (by omega) (by omega) (by omega)]
    exact memLoad_memStore _ _ (by decide) (by decide) _

private theorem cwdArgsMove {proc cap : Word} (c : CwdState m sp s)
    (args : CwdArgs s.ram (s.g 5) proc buf cap) (z : Steps (CwdMod sp) s t)
    (b : t.g 5 = sp-8) : CwdArgs t.ram (t.g 5) proc buf cap := by
  have f := effect c.real z
  have := c.w.lo
  have := c.w.hi
  have := slotNat c.w c.bp 64 (by decide) (y := 0xffffffffffffffc0) (by decide)
  have := slotNat c.w c.bp 72 (by decide) (y := 0xffffffffffffffb8) (by decide)
  have := slotNat c.w c.bp 80 (by decide) (y := 0xffffffffffffffb0) (by decide)
  have keep (x : Word) (a : sp.toNat-88 ≤ x.toNat) (b : x.toNat+8 ≤ sp.toNat-64) :
      memLoad t.ram x 64 = memLoad s.ram x 64 := by
    apply f.load _ _ (by omega)
    rintro y lo hi (hit|hit)
    · have := hit.2; omega
    have hx : y.toNat < 0x62943d := by
      rcases hit with h|h
      · exact Nat.lt_of_lt_of_le h.2 (by decide)
      exact h.2
    omega
  rw [b,←c.bp]
  exact ⟨(keep _ (by omega) (by omega)).trans args.size,
    (keep _ (by omega) (by omega)).trans args.procPtr,(keep _ (by omega) (by omega)).trans args.userPtr⟩

private def CwdReady (sp proc buf cap : Word) (xs : Spec.Bytes) (s : View) : Prop :=
  s.g 4 = sp-num 104 ∧ s.g 5 = sp-8 ∧
  if xs.length ≤ 256 then s.pc = 0x204fc9 ∧ s.g 7 = proc ∧ s.g 6 = buf ∧ s.g 2 = cap ∧
    memLoad s.ram (s.g 5+0xffffffffffffffc8) 64 = num (256-xs.length) ∧
    Suffix s.ram (256-xs.length) xs
  else s.pc = 0x205000 ∧ s.g 0 = einval

private theorem cwdRestore {proc cap : Word} (w : Window s.ram sp) (args : CwdArgs s.ram (s.g 5) proc buf cap)
    (ready : BuiltCwd sp xs s) :
    ∃ t, Steps (fun _ => False) s t ∧ CwdReady sp proc buf cap xs t := by
  obtain ⟨pc,ptr,bp,h⟩ := ready
  have a := (Steps.refl (fun _ => False) s).next i204fa6 pc
    (areaRead (frameArea w bp 80 (by decide) (by decide) (by decide)) rfl)
  have b := a.next i204faa rfl (areaRead (frameArea w bp 72 (by decide) (by decide) (by decide)) rfl)
  have d := b.next i204fae rfl (areaRead (frameArea w bp 64 (by decide) (by decide) (by decide)) rfl)
  have e := d.next i204fb2 rfl trivial
  have f := e.next i204fb9 rfl trivial
  have g := f.next i204fbc rfl rfl
  by_cases fit : xs.length ≤ 256
  · rw [ite_eq_left fit] at h
    refine ⟨_,g,ptr,bp,?_⟩
    rw [ite_eq_left fit]
    refine ⟨?_,args.procPtr,args.userPtr,args.size,h.2⟩
    change (if !(((s.g 3).setWidth 8 &&& (1#8)) == 0) then 0x204fc9#64 else 0x204fbe) = _
    rw [h.1]; rfl
  rw [ite_eq_right fit] at h
  have l := g.next i204fbe (by
    change (if !(((s.g 3).setWidth 8 &&& (1#8)) == 0) then 0x204fc9#64 else 0x204fbe) = _
    rw [h]; rfl) trivial
  refine ⟨_,l,ptr,bp,?_⟩
  rw [ite_eq_right fit]
  exact ⟨rfl,rfl⟩

private theorem cwdFill {path : Spec.Bytes} (tree : Tree m) (chain : ParentPath m i path)
    (c : CwdState m sp s) (pc : s.pc = 0x204eb8) (lt : i < 256) (cur : s.g 1 = num i) :
    ∃ t, Steps (CallerWrites sp) s t ∧
      CwdReady sp (s.g 7) (s.g 6) (s.g 2) (canonical i path) t := by
  have lo := c.w.lo
  have hi := c.w.hi
  have z := Steps.refl (CwdMod sp) s
  have a := z.next i204eb8 pc (pathWrite c.data (n := 255) rfl (by decide))
  have b := a.next i204ebf rfl trivial
  have d := b.next i204ec5 rfl trivial
  have e := d.next i204ec7 rfl rfl
  let m1 := memStore s.ram 0x6293ff (0#8)
  have nul : Suffix m1 255 [0] := Suffix.cons (n := 255) (m := s.ram)
    (xs := []) ⟨rfl,fun _ h => by contradiction⟩
  let flag := (((s.g 1).setWidth 32 &&& (s.g 1).setWidth 32) == 0)
  have test : flag = decide (i = 0) := testIndex lt cur
  by_cases root : i = 0
  · have yes : flag = true := test.trans (decide_eq_true root)
    have a1 := e.next i204ec9 (by
      change (if !flag then 0x204ed6#64 else 0x204ec9) = _
      rw [yes]; rfl) (pathWrite c.data.store (n := 254) rfl (by decide))
    have a2 := a1.next i204ed0 rfl trivial
    have a3 := a2.next i204ed6 rfl trivial
    have a4 := a3.next i204edd rfl trivial
    have a5 := a4.next i204edf rfl rfl
    have a6 := a5.next i204ee2 rfl rfl
    have a7 := a6.next i204fc0 (ite_eq_left yes)
      (cwdSlot (storeWindow (storeWindow c.w)) c.bp 56 (by decide) (by decide) (by decide) (by decide) rfl)
    have a8 := a7.next i204fc4 rfl trivial
    have a9 := a8.next i204fc7 rfl rfl
    have slot := slotNat c.w c.bp 56 (by decide) (y := 0xffffffffffffffc8) (by decide)
    have text := Suffix.cons (n := 254) (b := 0x2f#8) nul
    rw [show PathPos 254 = 0x6293fe by kernel_rfl] at text
    rw [canonical,ite_eq_left root]
    refine ⟨_,a9.weaken (cwdWiden sp),c.ptr,c.bp,?_⟩
    rw [ite_eq_left (by decide)]
    refine ⟨?_,rfl,rfl,rfl,memLoad_memStore _ _ (by decide) (by decide) _,
      text.stack (x := s.g 5+0xffffffffffffffc8) (v := (254#64)) (by omega) (by omega)⟩
    change (if (((mergeGPR 8 (if flag then 1#8 else 0#8) (s.g 3)).setWidth 8 &&& (1#8)) == 0)
      then 0x205000#64 else 0x204fc9) = _
    rw [lowByte,yes]; rfl
  have no : flag = false := test.trans (decide_eq_false root)
  have a1 := e.next i204ed6 (by
    change (if !flag then 0x204ed6#64 else 0x204ec9) = _
    rw [no]; rfl) trivial
  have a2 := a1.next i204edd rfl trivial
  have a3 := a2.next i204edf rfl rfl
  have a4 := a3.next i204ee2 rfl rfl
  have first := a4.weaken (cwdWiden sp)
  let u := i204ee2.step (i204edf.step (i204edd.step (i204ed6.step
    (i204ec7.step (i204ec5.step (i204ebf.step (i204eb8.step s)))))))
  have wu : Window u.ram sp := storeWindow c.w
  have s1 := (Steps.refl (StackPart sp) u).next i204ee8 (ite_eq_right (by change flag ≠ true; rw [no]; decide))
    (frameWrite wu c.bp 64 (by decide) (by decide) (by decide) rfl)
  have s2 := s1.next i204eec rfl (frameWrite (storeWindow wu) c.bp 72 (by decide) (by decide) (by decide) rfl)
  have s3 := s2.next i204ef0 rfl (frameWrite (storeWindow (storeWindow wu)) c.bp 80 (by decide) (by decide) (by decide) rfl)
  have s4 := s3.next i204ef4 rfl trivial
  have s5 := s4.next i204efa rfl (frameWrite (storeWindow (storeWindow (storeWindow wu))) c.bp 56
    (by decide) (by decide) (by decide) rfl)
  have s6 := s5.next i204efe rfl trivial
  let v := i204efe.step (i204efa.step (i204ef4.step (i204ef0.step (i204eec.step (i204ee8.step u)))))
  have before := first.trans (s6.weaken (fun _ h => .inl h))
  have eff := effect c.real before
  have cv : CwdState m sp v :=
    ⟨eff.real,eff.window c.w,eff.data c.data,eff.tables c.same (fun x h => by
      have := outside c.w x h; omega),c.ptr,c.bp⟩
  have args : CwdArgs v.ram (v.g 5) (s.g 7) (s.g 6) (s.g 2) := saveCwd wu c.bp _
  have out : Suffix v.ram 255 [0] :=
    Suffix.after (s := u) nul (effect (effect c.real first).real s6)
      (fun _ h => .inr (Nat.le_trans (by decide) h.1))
  have zero : (v.g 3).setWidth 8 = 0 := by
    change (mergeGPR 8 (if flag then 1#8 else 0#8) (s.g 3)).setWidth 8 = _
    rw [lowByte,no]; rfl
  obtain ⟨t,y,built⟩ := cwdWalk (fuel := 256) tree chain root cv rfl cur rfl zero out rfl
    (by decide) (by decide)
  obtain ⟨t',step,ready⟩ := cwdRestore ((effect cv.real y).window cv.w)
    (cwdArgsMove cv args y built.2.2.1) built
  rw [canonical,ite_eq_right root]
  exact ⟨_,(before.trans (y.weaken (cwdWiden sp))).trans (step.weaken (fun _ h => False.elim h)),ready⟩

private theorem cwdRet (o : Ordinary r) (h : Reached r k root 0x205000)
    (map : Direct.Mapped r k root) (w : Window (r.state k).cpu.external sp)
    (rsp : reg (stage r k) 4 = sp - num 104)
    (top : memLoad (r.state k).cpu.external sp 64 = ret) (low : ret.toNat < 2^32) :
    ∃ l, Reached r l root ret ∧ reg (stage r l) 4 = sp + 8 ∧
      reg (stage r l) 0 = reg (stage r k) 0 ∧ Flow r k l (fun _ => False) := by
  have z0 := beginSegment (fun _ => False) h map
  let st := reg (stage r k) 4
  have z1 := z0.next o i205000 rfl trivial
  have p1 : st + 56#64 = sp - num 48 := by
    unfold st
    rw [rsp]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have z2 := z1.next o i205004 rfl (atReturn w (frame := 48) (by decide) p1)
  have p2 : st + 56#64 + 8 = sp - num 40 := by
    unfold st
    rw [rsp]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have z3 := z2.next o i205005 rfl (atReturn w (frame := 40) (by decide) p2)
  have p3 : st + 56#64 + 8 + 8 = sp - num 32 := by
    unfold st
    rw [rsp]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have z4 := z3.next o i205007 rfl (atReturn w (frame := 32) (by decide) p3)
  have p4 : st + 56#64 + 8 + 8 + 8 = sp - num 24 := by
    unfold st
    rw [rsp]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have z5 := z4.next o i205009 rfl (atReturn w (frame := 24) (by decide) p4)
  have p5 : st + 56#64 + 8 + 8 + 8 + 8 = sp - num 16 := by
    unfold st
    rw [rsp]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have z6 := z5.next o i20500b rfl (atReturn w (frame := 16) (by decide) p5)
  have p6 : st + 56#64 + 8 + 8 + 8 + 8 + 8 = sp - num 8 := by
    unfold st
    rw [rsp]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have z7 := z6.next o i20500d rfl (atReturn w (frame := 8) (by decide) p6)
  have p7 : st + 56#64 + 8 + 8 + 8 + 8 + 8 + 8 = sp := by
    unfold st
    rw [rsp]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    refine Eq.trans ?_ (BitVec.add_zero sp)
    exact congrArg (sp + ·) (by decide)
  have pc : memLoad (r.state k).cpu.external (st + 56#64 + 8 + 8 + 8 + 8 + 8 + 8) 64 = ret := by rw [p7,top]
  have endCell : Cell (r.state k).cpu.external (st + 56#64 + 8 + 8 + 8 + 8 + 8 + 8) := by
    rw [p7]
    exact w.cell (by omega) (Nat.le_refl _)
  have low' : (memLoad (r.state k).cpu.external (st + 56#64 + 8 + 8 + 8 + 8 + 8 + 8) 64).toNat < 2^32 := by rw [pc]; exact low
  have done := z7.next o i20500e rfl ⟨endCell,low'⟩
  exact ⟨_,done.dest pc,(done.model.regs 4).trans (congrArg (· + 8) p7),
    done.model.regs 0,done.flow⟩

private theorem cwdEnter (o : Ordinary r) (h : Reached r k root 0x204e80)
    (map : Direct.Mapped r k root) (proc : reg (stage r k) 7 = Roles.procAddr who)
    (w : Window (r.state k).cpu.external (reg (stage r k) 4))
    (d : Data (r.state k).cpu.external) (enabled : hasFs (r.state k).cpu.external who)
    (bound : cwd (r.state k).cpu.external who < 256)
    (linked : links (r.state k).cpu.external (cwd (r.state k).cpu.external who) ≠ 0) :
    ∃ l t, Segment r k l root (StackPart (reg (stage r k) 4)) t ∧
      CwdState (r.state k).cpu.external (reg (stage r k) 4) t ∧ t.pc = 0x204eb8 ∧
      t.g 1 = num (cwd (r.state k).cpu.external who) ∧ t.g 7 = Roles.procAddr who ∧
      t.g 2 = reg (stage r k) 2 ∧ t.g 6 = reg (stage r k) 6 := by
  let sp := reg (stage r k) 4
  let m := (r.state k).cpu.external
  let dir := cwd m who
  let x := memLoad m (reg (stage r k) 7 + 0x2d4) 32
  have flag : LowArea m (fsFlag r k) 4 := by
    unfold fsFlag; rw [proc]
    exact procField d who (n := 0x2c4) (by decide)
  have on : memLoad m (fsFlag r k) 32 ≠ 0 := by unfold fsFlag; rw [proc]; exact enabled
  have loc : LowArea m (reg (stage r k) 7 + 0x2d4) 4 := by
    rw [proc]; exact procField d who (n := 0x2d4) (by decide)
  have idx : x = BitVec.ofNat 32 dir := by
    unfold x dir cwd; rw [proc,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have addr : inodeOffset x + 0x222afc = base dir + 28 := by
    rw [idx]; exact fieldEq bound 28
  have live : LowArea m (inodeOffset x + 0x222afc) 4 := by
    rw [addr]
    have lim : dir < 256 := bound
    have := baseNat (i := dir) lim
    have : (base dir + 28).toNat = (base dir).toNat + 28 := displaced _ 28 (by omega)
    exact Live.area d (by decide) (by decide) (by omega) (by omega)
  have eq : memLoad m (inodeOffset x + 0x222afc) 32 ≠ 0#32 := by rw [addr]; exact linked
  have z := beginSegment (StackPart sp) h map
  have a := z.next o i204e80 rfl (areaRead flag rfl)
  have b := a.next o i204e87 rfl rfl
  have c := b.next o i204e8d (nextByNe on) (areaRead loc rfl)
  have f := c.next o i204e93 rfl trivial
  have g := f.next o i204e9a rfl (areaRead live rfl)
  have j := g.next o i204ea1 rfl rfl
  have z3 := j.next o i204ea7 (nextByNe eq) (pushFrame w j 8 rfl (by decide))
  have z4 := z3.next o i204ea8 rfl trivial
  have z5 := z4.next o i204eab rfl (pushFrame w z4 16 (by
    change sp - 8 - 8 = sp - num 16
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)) (by decide))
  have z6 := z5.next o i204ead rfl (pushFrame w z5 24 (by
    change sp - 8 - 8 - 8 = sp - num 24
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)) (by decide))
  have z7 := z6.next o i204eaf rfl (pushFrame w z6 32 (by
    change sp - 8 - 8 - 8 - 8 = sp - num 32
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)) (by decide))
  have z8 := z7.next o i204eb1 rfl (pushFrame w z7 40 (by
    change sp - 8 - 8 - 8 - 8 - 8 = sp - num 40
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)) (by decide))
  have z9 := z8.next o i204eb3 rfl (pushFrame w z8 48 (by
    change sp - 8 - 8 - 8 - 8 - 8 - 8 = sp - num 48
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)) (by decide))
  have z10 := z9.next o i204eb4 rfl trivial
  have ptr : sp-8-8-8-8-8-8-0x38#64 = sp-num 104 := by
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  refine ⟨_,_,z10,⟨⟨_,_,_,o,z10.reach,z10.map,z10.model⟩,?_,?_,?_,ptr,rfl⟩,rfl,
    (congrArg (BitVec.setWidth 64) idx).trans (slotWord32 bound),proc,rfl,rfl⟩
  · exact storeWindow (storeWindow (storeWindow (storeWindow (storeWindow (storeWindow w)))))
  · exact d.store.store.store.store.store.store
  · intro x hit
    have := hit.2
    have pro : Protected x := .inl (by omega)
    exact (z10.model.mem x pro).symm.trans (z10.flow.frame x pro (fun h => by have := h.1; omega))

private theorem cwdSupply (o : Ordinary r) (h : Reached r k root 0x204fc9)
    (map : Direct.Mapped r k root) (w : Window (r.state k).cpu.external sp)
    (bp : reg (stage r k) 5 = sp-8) (ptr : reg (stage r k) 4 = sp-num 104)
    (user : reg (stage r k) 6 = buf) (proc : reg (stage r k) 7 = Roles.procAddr who)
    (size : reg (stage r k) 2 = x) (n : Nat) (le : n ≤ 256)
    (start : memLoad (r.state k).cpu.external (reg (stage r k) 5+0xffffffffffffffc8) 64 = num (256-n)) :
    ∃ l, Direct.Mapped r l root ∧ Flow r k l (fun _ => False) ∧ reg (stage r l) 4 = sp-num 104 ∧
      (if n > x.toNat then Reached r l root 0x205000 ∧ reg (stage r l) 0 = einval else
        Reached r l root 0x204fed ∧ reg (stage r l) 7 = Roles.procAddr who ∧
        reg (stage r l) 6 = buf ∧ reg (stage r l) 2 = PathPos (256-n) ∧
        reg (stage r l) 1 = num n ∧ reg (stage r l) 13 = num n) := by
  let len := 256 - cwdStart r k
  have eq : len = num n := by
    unfold len cwdStart
    rw [start,show (256 : Word) = num 256 from rfl,wcLess (by omega) (by omega),Nat.sub_sub_self le]
  have rd := frameArea w bp 56 (n := 8) (y := 0xffffffffffffffc8) (by decide) (by decide) (by decide)
  have a := beginSegment (fun _ => False) h map
  have b := a.next o i204fc9 rfl trivial
  have c := b.next o i204fcf rfl (areaRead rd rfl)
  have d := c.next o i204fd3 rfl trivial
  have e := d.next o i204fda rfl trivial
  have f := e.next o i204fdd rfl rfl
  have br : (if condHolds 7 (cmpSpec len (reg (stage r k) 2)) then 0x205000#64 else 0x204fdf) =
      (if n > x.toNat then 0x205000 else 0x204fdf) := by
    rw [eq,size,cmpSpec_ja,num_small (by omega)]; simp only [decide_eq_true_eq]; rfl
  by_cases small : n > x.toNat
  · simp only [small,↓reduceIte]
    exact ⟨_,f.map,f.flow,(f.model.regs 4).trans ptr,f.dest (br.trans (ite_eq_left small)),f.model.regs 0⟩
  simp only [small,↓reduceIte]
  have y := f.next o i204fdf (br.trans (ite_eq_right small)) (areaRead rd rfl)
  have u := y.next o i204fe3 rfl trivial
  have v := u.next o i204fea rfl trivial
  exact ⟨_,v.map,v.flow,(v.model.regs 4).trans ptr,v.reach,(v.model.regs 7).trans proc,
    (v.model.regs 6).trans user,(v.model.regs 2).trans ((congrArg (· + 0x629300) start).trans
      (BitVec.add_comm _ _)),(v.model.regs 1).trans eq,(v.model.regs 13).trans eq⟩

private theorem cwdCopyReturn (o : Ordinary r) (h : Reached r k root 0x204fed)
    (map : Direct.Mapped r k root) (w : Window (r.state k).cpu.external sp)
    (cell : Contains (r.state k).cpu.external sp ret) (low : ret.toNat < 2^32)
    (data : Data (r.state k).cpu.external) (ptr : reg (stage r k) 4 = sp-num 104)
    (proc : reg (stage r k) 7 = Roles.procAddr who) (user : reg (stage r k) 6 = buf)
    (src : reg (stage r k) 2 = PathPos (256-xs.length))
    (count : reg (stage r k) 1 = num xs.length) (r13 : reg (stage r k) 13 = num xs.length)
    (small : xs.length ≤ 256) (pos : 0 < xs.length)
    (img : ImageAt (r.state k).cpu.external (linear (PathPos (256-xs.length))) xs)
    (pp : CopyPlan (r.state k).cpu.external who buf xs.length ok) :
    ∃ j, Reached r j root ret ∧ reg (stage r j) 4 = sp+8 ∧
      reg (stage r j) 0 = (if ok then num xs.length else eft) ∧
      Flow r k j (SentWrites sp who buf xs.length ok) ∧
      (ok = true → ImageAt (r.state j).cpu.external (userByte who buf) xs) := by
  have := w.lo
  have := w.hi
  have bd : (sp-num 112).toNat = sp.toNat-112 := by
    rw [sub_word_toNat (by change 112 ≤ sp.toNat; omega)]; rfl
  have push : Pushed r k root 0x205b90 (sp-num 112) 0x204ff2 :=
    call o h (by
      rw [ptr]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl)
      (w.cell (by omega) (by omega)) 0xb9e b204fed (by decide)
  have loc := pathNat (n := 256-xs.length) (by omega)
  obtain ⟨j,back,mp,rv,fl,after⟩ := sendAt (n := xs.length) (depth := 112) o w map
    (by decide) push (by decide) proc user src count pp pos (by unfold chunkMax; omega)
    (Live.area data (by decide) (by decide) (by omega) (by omega)) (by omega) (by omega) rfl img
  have a := beginSegment (fun _ => False) back.dest mp
  have b := a.next o i204ff2 rfl trivial
  have c := b.next o i204ff5 rfl trivial
  have d := c.next o i204ffc rfl rfl
  have res : reg (stage r (j+3)) 0 = (if ok then num xs.length else eft) := by
    apply (d.model.regs 0).trans
    change (if ((reg (stage r j) 0 &&& reg (stage r j) 0) == 0) then reg (stage r j) 13 else eft) = _
    rw [rv,back.keep 13 (by decide) (by decide),push.regs 13 (by decide),r13]
    cases ok <;> rfl
  have rsp : reg (stage r (j+3)) 4 = sp-num 104 := by
    rw [d.model.regs]
    change reg (stage r j) 4 = _
    rw [back.ptr]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  have gen := fl.trans (d.flow.allow (fun _ h => False.elim h))
  obtain ⟨l,dest,ptr,v,y⟩ := cwdRet o d.reach d.map (w.move gen) rsp (sentTop w cell gen) low
  exact ⟨l,dest,ptr,v.trans res,gen.trans (y.allow (fun _ h => False.elim h)),
    fun yes => keepImage (d.flow.trans y) (pp.bounds yes) (after yes)⟩

def CwdPlan (m : Ram) (who : Fin 16) (buf cap : Word) (ok : Bool) :=
  ∀ path, ascend m (cwd m who) 256 = some path →
    let bs := canonical (cwd m who) path
    bs.length ≤ 256 → bs.length ≤ cap.toNat → CopyPlan m who buf bs.length ok

def CwdReply (r : KernelRun) (k l : Nat) (root ret : Word) (who : Fin 16)
    (buf cap : Word) (ok : Bool) :=
  let m := (r.state k).cpu.external
  let rv := (cwdCall m who (userByte who buf) cap.toNat ok).1
  let top := reg (stage r k) 4
  Complete r k l root ret rv .none (CallerWrites top) ∧
      (rv = eacces ∨ rv = enoent ∨ rv = einval ∨ rv = eft) ∨
  ∃ path, ParentPath m (cwd m who) path ∧
    let bs := canonical (cwd m who) path
    ok = true ∧ rv = num bs.length ∧ bs.length ≤ 256 ∧ bs.length ≤ cap.toNat ∧
      Complete r k l root ret rv .none (SentWrites top who buf bs.length ok) ∧
      ImageAt (r.state l).cpu.external (userByte who buf) bs

private theorem cwdLinked {cap : Word} (o : Ordinary r) (h : Reached r k root 0x204e80)
    (map : Direct.Mapped r k root) (w : Window (r.state k).cpu.external (reg (stage r k) 4))
    (cell : Contains (r.state k).cpu.external (reg (stage r k) 4) ret) (low : ret.toNat < 2^32)
    (data : Data (r.state k).cpu.external) (proc : reg (stage r k) 7 = Roles.procAddr who)
    (out : reg (stage r k) 6 = buf) (capacity : reg (stage r k) 2 = cap)
    (tree : Tree (r.state k).cpu.external) (cur : cwd (r.state k).cpu.external who < 256)
    (enabled : hasFs (r.state k).cpu.external who)
    (linked : links (r.state k).cpu.external (cwd (r.state k).cpu.external who) ≠ 0)
    (plan : CwdPlan (r.state k).cpu.external who buf cap ok) :
    ∃ j, CwdReply r k j root ret who buf cap ok := by
  obtain ⟨path,eq,chain⟩ := cwd_chain tree cur
  let bs := canonical (cwd (r.state k).cpu.external who) path
  have pos : 0 < bs.length := by unfold bs canonical; split <;> simp
  have val : (cwdCall (r.state k).cpu.external who (userByte who buf) cap.toNat ok).1 =
      (if bs.length > 256 ∨ bs.length > cap.toNat then einval else if ok then num bs.length else eft) := by
    unfold cwdCall
    dsimp only
    rw [ite_eq_right enabled,ite_eq_right linked,eq]
    change (if bs.length > 256 ∨ bs.length > cap.toNat then (einval,_) else Spec.send _ _ bs ok _).1 = _
    split
    · rfl
    cases ok <;> rfl
  have fail {a : Nat} (fl : Flow r k a (CallerWrites (reg (stage r k) 4)))
      (mp : Direct.Mapped r a root) (dest : Reached r a root 0x205000)
      (ptr : reg (stage r a) 4 = reg (stage r k) 4-num 104) (bad : reg (stage r a) 0 = einval)
      (short : bs.length > 256 ∨ bs.length > cap.toNat) : ∃ j, CwdReply r k j root ret who buf cap ok := by
    obtain ⟨j,d,p,v,y⟩ := cwdRet o dest mp (w.move fl) ptr (callerCell w cell fl).value low
    refine ⟨j,?_⟩
    dsimp only [CwdReply]
    rw [val,ite_eq_left short]
    exact .inl ⟨noEdit w d p (v.trans bad) (fl.trans (y.allow (fun _ h => False.elim h))),.inr (.inr (.inl rfl))⟩
  obtain ⟨a,s,front,c,pc,i,pr,sz,usr⟩ := cwdEnter o h map proc w data enabled cur linked
  obtain ⟨t,z,ready⟩ := cwdFill tree chain c pc cur i
  obtain ⟨l,u⟩ := z.run o front.reach front.map front.model
  have before := (front.flow.allow (fun _ h => Or.inl h)).trans u.flow
  obtain ⟨ptr,bp,res⟩ := ready
  by_cases fit : bs.length ≤ 256
  case neg =>
    rw [ite_eq_right fit] at res
    exact fail before u.map (u.dest res.1) ((u.model.regs 4).trans ptr)
      ((u.model.regs 0).trans res.2) (.inl (by omega))
  rw [ite_eq_left fit] at res
  obtain ⟨d,p,b,cap',loc,img⟩ := res
  have := w.lo
  have := w.hi
  have := slotNat w bp 56 (by decide) (y := 0xffffffffffffffc8) (by decide)
  have start : memLoad (r.state l).cpu.external (reg (stage r l) 5+0xffffffffffffffc8) 64 = num (256-bs.length) := by
    rw [u.model.regs]; exact (mirrorWord u.model _ _ (by omega)).trans loc
  obtain ⟨j,mp,fl,rsp,exit⟩ := cwdSupply o (u.dest d) u.map (w.move before) ((u.model.regs 5).trans bp)
    ((u.model.regs 4).trans ptr) ((u.model.regs 6).trans (b.trans (usr.trans out)))
    ((u.model.regs 7).trans (p.trans pr)) ((u.model.regs 2).trans (cap'.trans (sz.trans capacity)))
    bs.length fit start
  have all := before.trans (fl.allow (fun _ h => False.elim h))
  by_cases small : bs.length > cap.toNat
  · rw [ite_eq_left small] at exit
    exact fail all mp exit.1 rsp exit.2 (.inr small)
  rw [ite_eq_right small] at exit
  obtain ⟨d,proc',user,src,cnt,r13⟩ := exit
  have image : ImageAt (r.state j).cpu.external (linear (PathPos (256-bs.length))) bs := by
    intro a lt
    have addr : (linear (PathPos (256-bs.length)) a).toNat = 0x629300+(256-bs.length+a) := by
      rw [linear,pathStep,pathNat (by omega)]
    exact (flowMemLoadEq fl _ 8 (by omega) (fun _ _ => id)).trans
      ((mirrorWord u.model _ _ (by omega)).trans (img.2 a lt))
  have pp := (plan path eq fit (by exact Nat.le_of_not_lt small)).move pos all (boundedWrites w)
  obtain ⟨v,pc',ptr',rv,cp,bytes⟩ := cwdCopyReturn o d mp (w.move all) (callerCell w cell all) low
    (data.move all) rsp proc' user src cnt r13 fit pos image pp
  refine ⟨v,?_⟩
  dsimp only [CwdReply]
  rw [val,ite_eq_right (by omega)]
  cases ok with
  | false =>
    exact .inl ⟨noEdit w pc' ptr' rv (all.trans (cp.allow (fun _ h =>
      h.elim id (fun h => False.elim (Bool.false_ne_true h.1))))),.inr (.inr (.inr rfl))⟩
  | true =>
    have flow := (all.allow (fun _ h => Or.inl h)).trans cp
    exact .inr ⟨path,chain,rfl,rfl,fit,Nat.le_of_not_lt small,
      ⟨pc',ptr',rv,flow,preserve (flow.allow (sentMask w))⟩,bytes rfl⟩

theorem sys_getcwd_direct {cap : Word} (o : Ordinary r) (h : Reached r k root 0x204e80)
    (map : Direct.Mapped r k root) (w : Window (r.state k).cpu.external (reg (stage r k) 4))
    (cell : Contains (r.state k).cpu.external (reg (stage r k) 4) ret) (low : ret.toNat < 2^32)
    (data : Data (r.state k).cpu.external) (proc : reg (stage r k) 7 = Roles.procAddr who)
    (out : reg (stage r k) 6 = buf) (capacity : reg (stage r k) 2 = cap)
    (tree : Tree (r.state k).cpu.external) (cur : cwd (r.state k).cpu.external who < 256)
    (plan : CwdPlan (r.state k).cpu.external who buf cap ok) :
    ∃ j, CwdReply r k j root ret who buf cap ok := by
  by_cases on : hasFs (r.state k).cpu.external who
  case neg =>
    have off : memLoad (r.state k).cpu.external (Roles.procAddr who + 0x2c4) 32 = 0 := Classical.byContradiction on
    have rd : LowArea (r.state k).cpu.external (fsFlag r k) 4 := by
      unfold fsFlag; rw [proc]; exact procField data who (n := 0x2c4) (by decide)
    have z := sys_getcwd_denied o h rfl cell low rd.1 (by unfold fsFlag; rw [proc]; exact off)
    refine ⟨k+4,?_⟩
    dsimp only [CwdReply,cwdCall]
    rw [ite_eq_left off]
    exact .inl ⟨noEdit w z.result.dest z.result.rsp z.result.rax
      (z.result.flow.allow (fun _ h => False.elim h)),.inl rfl⟩
  by_cases gone : links (r.state k).cpu.external (cwd (r.state k).cpu.external who) = 0
  · obtain ⟨d,v,p,fl,_⟩ := getcwd_unlinked o h map proc cell low data on cur gone
    refine ⟨k+8,?_⟩
    dsimp only [CwdReply,cwdCall]
    rw [ite_eq_right on,ite_eq_left gone]
    exact .inl ⟨noEdit w d p v (fl.allow (fun _ h => False.elim h)),.inr (.inl rfl)⟩
  exact cwdLinked o h map w cell low data proc out capacity tree cur on gone plan

end End
namespace Spec
variable {m m' : Ram} {n : Nat}
private theorem Outside.trans {m'' : Ram} (a : Outside m m' P) (b : Outside m' m'' P) :
    Outside m m'' P := fun x h => (b x h).trans (a x h)

private theorem Outside.store {v : BitVec n} (x : Word) (h : ∀ j < n/8, P (x + num j)) :
    Outside m (memStore m x v) P := by
  intro z off
  exact memStore_getElem?_of_ne _ _ _ _ fun j hj eq => off (eq ▸ h j hj)

private theorem Outside.read (h : Outside m m' P) (x : Word) (bits : Nat)
    (off : ∀ j < bits/8, ¬P (x + num j)) : memLoad m' x bits = memLoad m x bits :=
  memLoad_eq_of_bytes _ _ _ _ fun j hj => h _ (off j hj)

end Spec
namespace End
open Spec
variable {s t : View} {m m' : Ram} {i n j : Nat} {x y buf hub : Word}
variable {xs ys : Spec.Bytes} {src dst : Word} {who : Fin 16} {ok : Bool}
variable {file : Fin 128} {fd : Fin 32} {count : Word} {is : List Nat}
private theorem zeroStep (pc : s.pc = 0x206f00) (data : Data s.ram)
    (startAt : s.g 0 = x) (count : s.g 2 = num n) (zero : (s.g 6).setWidth 8 = 0)
    (idx : s.g 1 = num i) (lt : i < n) (cap : n ≤ 0x2068)
    (lb : 0x20d210 ≤ x.toNat) (ub : x.toNat + n ≤ 0x62a980) :
    ∃ t, Steps (RangeMask x n) s t ∧ t.ram = memStore s.ram (x + num i) (0#8) ∧
      (∀ j, j ≠ 1 → t.g j = s.g j) ∧ t.g 1 = num (i+1) ∧
      t.pc = (if i+1 = n then 0x206f0c else 0x206f00) := by
  have addr : s.g 0 + (s.g 1 <<< 0) + 0 = x + num i := by rw [startAt,idx]; simp
  have pos := displaced x i (by omega)
  have z := Steps.refl (RangeMask x n) s
  have a := z.next i206f00 pc (by
    change WritableBytes s (s.g 0 + (s.g 1 <<< 0) + 0) 1 _
    rw [addr]
    refine areaWrite (Live.area data (by decide) (by decide) (by omega) (by omega)) rfl ?_
    intro j hj
    have := Pipes.small_add (a := x + num i) (i := j) (by omega)
    exact ⟨by omega,by omega⟩)
  have b := a.next i206f04 rfl trivial
  have c := b.next i206f07 rfl trivial
  have e := c.next i206f0a rfl rfl
  have nxt : s.g 1 + 1 = num (i+1) := by rw [idx,num_inc]
  refine ⟨_,e,?_,fun _ h => ite_eq_right h,nxt,?_⟩
  · change memStore s.ram (s.g 0 + (s.g 1 <<< 0) + 0) ((s.g 6).setWidth 8) = _
    rw [addr,zero]; rfl
  · change (if !condHolds 4 (cmpSpec (s.g 2) (s.g 1 + 1)) then 0x206f00 else 0x206f0c) = _
    rw [nxt,count,condHolds_4,cmpSpec_ZF]
    by_cases done : i+1 = n
    · rw [done]; simp
    have ne : num n ≠ num (i+1) := by
      intro bad
      have e := congrArg BitVec.toNat bad
      rw [num_small (by omega),num_small (by omega)] at e
      omega
    rw [beq_eq_false_iff_ne.mpr ne,ite_eq_right done]
    rfl

private theorem zeroLoop (pc : s.pc = 0x206f00) (w : Workspace s.ram sp)
    (startAt : s.g 0 = x) (count : s.g 2 = num n) (zero : (s.g 6).setWidth 8 = 0)
    (idx : s.g 1 = num i) (cap : n ≤ 0x2068)
    (lb : 0x20d210 ≤ x.toNat) (ub : x.toNat + n ≤ 0x62a980)
    (left : Nat) (total : i+left+1 = n) :
    ∃ t, Steps (RangeMask x n) s t ∧ t.pc = 0x206f0c ∧ Workspace t.ram sp ∧
      (∀ j, j ≠ 1 → t.g j = s.g j) ∧ Outside s.ram t.ram (RangeMask x n) ∧
      (∀ j, i ≤ j → j < n → atByte t.ram x j = 0) ∧
      Outside s.ram t.ram (RangeMask (x + num i) (n-i)) := by
  induction left generalizing i s with
  | _ =>
    have lt : i < n := by omega
    obtain ⟨v,z,ram,g,inc,branch⟩ := zeroStep pc w.data startAt count zero idx lt cap lb ub
    have pos := displaced x i (by omega)
    have keep : Workspace v.ram sp := by rw [ram]; exact w.store
    have before : Outside s.ram v.ram (RangeMask x n) := by
      rw [ram]
      apply Outside.store
      intro j hj
      have := displaced (x + num i) j (by omega)
      exact ⟨by omega,by omega⟩
    have tail : Outside s.ram v.ram (RangeMask (x + num i) (n-i)) := by
      rw [ram]
      apply Outside.store
      intro j hj
      have := displaced (x + num i) j (by omega)
      exact ⟨by omega,by omega⟩
    have byte : atByte v.ram x i = 0 := by
      rw [ram]
      exact memLoad_memStore_8 _ _ _
    first
    | have endAt : i+1 = n := by omega
      rw [ite_eq_left endAt] at branch
      exact ⟨_,z,branch,keep,g,before,fun j l h => by rw [show j = i by omega]; exact byte,tail⟩
    | rename_i rest ih
      rw [ite_eq_right (by omega)] at branch
      obtain ⟨t,f,q,a,h,stable,bytes,skip⟩ := ih branch keep
        ((g 0 (by decide)).trans startAt) ((g 2 (by decide)).trans count)
        (by rw [g 6 (by decide),zero]) inc (by omega)
      have newPos := displaced x (i+1) (by omega)
      refine ⟨_,z.trans f,q,a,fun j hj => (h j hj).trans (g j hj),before.trans stable,?_,tail.trans ?_⟩
      · intro j l b
        by_cases e : i = j
        · subst j
          unfold atByte
          rw [skip.read _ 8 (by
            intro u hu
            have := displaced (x + num i) u (by omega)
            unfold RangeMask; omega)]
          exact byte
        exact bytes j (by omega) b
      · intro y bad
        exact skip y (by unfold RangeMask at *; omega)

private theorem zeroReturn (pc : s.pc = 0x206f00) (w : Workspace s.ram sp)
    (ptr : s.g 4 = sp-8-8) (bp : memLoad s.ram (sp-8-8) 64 = p)
    (top : memLoad s.ram (sp-8) 64 = ret) (low : ret.toNat < 2^32)
    (startAt : s.g 0 = x) (count : s.g 2 = num n) (zero : (s.g 6).setWidth 8 = 0)
    (idx : s.g 1 = 0) (pos : 0 < n) (cap : n ≤ 0x2068)
    (lb : 0x20d210 ≤ x.toNat) (ub : x.toNat + n ≤ 0x62a980) :
    ∃ t, Steps (RangeMask x n) s t ∧ t.pc = ret ∧ t.g 4 = sp ∧ t.g 5 = p ∧
      (∀ j, j ≠ 1 → j ≠ 4 → j ≠ 5 → t.g j = s.g j) ∧
      (∀ j < n, atByte t.ram x j = 0) := by
  have lo := w.low
  have hi := w.high
  have a := sub8_toNat (a := sp) (by omega)
  have b := sub8_toNat (a := sp-8) (by omega)
  obtain ⟨v,z,q,u,g,unchanged,bytes,_⟩ := zeroLoop (i := 0) pc w startAt count zero idx cap lb ub
    (n-1) (by omega)
  have keep (y : Word) (l : sp.toNat - 16 ≤ y.toNat) (h : y.toNat + 8 ≤ sp.toNat) :
      memLoad v.ram y 64 = memLoad s.ram y 64 := by
    refine unchanged.read y 64 ?_
    intro j hj
    have := displaced y j (by omega)
    unfold RangeMask
    omega
  have rsp := (g 4 (by decide)).trans ptr
  have next : v.g 4 + 8 = sp-8 := by rw [rsp,BitVec.sub_add_cancel]
  have done : v.g 4 + 8 + 8 = sp := by rw [next,BitVec.sub_add_cancel]
  have old : memLoad v.ram (v.g 4) 64 = p := by rw [rsp,keep _ (by omega) (by omega),bp]
  have ret' : memLoad v.ram (v.g 4+8) 64 = ret := by rw [next,keep _ (by omega) (by omega),top]
  have cell1 : Cell v.ram (v.g 4) := by rw [rsp]; exact u.cell (by omega) (by omega)
  have cell2 : Cell v.ram (v.g 4+8) := by rw [next]; exact u.cell (by omega) (by omega)
  have pop := z.next i206f0c q cell1
  have low' : (memLoad v.ram (v.g 4+8) 64).toNat < 2^32 := by rw [ret']; exact low
  have final := pop.next i206f0d rfl ⟨cell2,low'⟩
  refine ⟨_,final,ret',done,old,?_,fun j hj => bytes j (Nat.zero_le _) hj⟩
  intro j n r b
  change put (put (put v.g 5 _) 4 _) 4 _ j = _
  rw [put,ite_eq_right r,put,ite_eq_right r,put,ite_eq_right b,g _ n]

private theorem dentLeave (o : Ordinary r) (h : Reached r k root 0x2045d4)
    (map : Direct.Mapped r k root) (w : Window (r.state k).cpu.external sp)
    (rsp : reg (stage r k) 4 = sp - num 96 + 8)
    (top : memLoad (r.state k).cpu.external sp 64 = ret) (low : ret.toNat < 2^32) :
    ∃ l, Reached r l root ret ∧ reg (stage r l) 4 = sp + 8 ∧
      reg (stage r l) 0 = reg (stage r k) 0 ∧ Flow r k l (fun _ => False) := by
  have z0 := beginSegment (fun _ => False) h map
  let st := reg (stage r k) 4
  have z1 := z0.next o i2045d4 rfl trivial
  have p1 : st + 40#64 = sp - num 48 := by
    unfold st
    rw [rsp]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have z2 := z1.next o i2045d8 rfl (atReturn w (frame := 48) (by decide) p1)
  have p2 : st + 40#64 + 8 = sp - num 40 := by
    unfold st
    rw [rsp]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have z3 := z2.next o i2045d9 rfl (atReturn w (frame := 40) (by decide) p2)
  have p3 : st + 40#64 + 8 + 8 = sp - num 32 := by
    unfold st
    rw [rsp]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have z4 := z3.next o i2045db rfl (atReturn w (frame := 32) (by decide) p3)
  have p4 : st + 40#64 + 8 + 8 + 8 = sp - num 24 := by
    unfold st
    rw [rsp]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have z5 := z4.next o i2045dd rfl (atReturn w (frame := 24) (by decide) p4)
  have p5 : st + 40#64 + 8 + 8 + 8 + 8 = sp - num 16 := by
    unfold st
    rw [rsp]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have z6 := z5.next o i2045df rfl (atReturn w (frame := 16) (by decide) p5)
  have p6 : st + 40#64 + 8 + 8 + 8 + 8 + 8 = sp - num 8 := by
    unfold st
    rw [rsp]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have z7 := z6.next o i2045e1 rfl (atReturn w (frame := 8) (by decide) p6)
  have p7 : st + 40#64 + 8 + 8 + 8 + 8 + 8 + 8 = sp := by
    unfold st
    rw [rsp]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    refine Eq.trans ?_ (BitVec.add_zero sp)
    exact congrArg (sp + ·) (by decide)
  have pc : memLoad (r.state k).cpu.external (st + 40#64 + 8 + 8 + 8 + 8 + 8 + 8) 64 = ret := by rw [p7,top]
  have endCell : Cell (r.state k).cpu.external (st + 40#64 + 8 + 8 + 8 + 8 + 8 + 8) := by
    rw [p7]
    exact w.cell (by omega) (Nat.le_refl _)
  have low' : (memLoad (r.state k).cpu.external (st + 40#64 + 8 + 8 + 8 + 8 + 8 + 8) 64).toNat < 2^32 := by rw [pc]; exact low
  have done := z7.next o i2045e2 rfl ⟨endCell,low'⟩
  exact ⟨_,done.dest pc,(done.model.regs 4).trans (congrArg (· + 8) p7),
    done.model.regs 0,done.flow⟩

private theorem dentCommit (o : Ordinary r) (h : Reached r k root 0x2045ba)
    (map : Direct.Mapped r k root) (file : Fin 128)
    (slot : LowArea (r.state k).cpu.external (savedOfile r k) 8)
    (which : memLoad (r.state k).cpu.external (savedOfile r k) 64 = ofileAddr file)
    (offset : LowArea (r.state k).cpu.external (ofileAddr file + 16) 8)
    (w : Window (r.state k).cpu.external sp)
    (rsp : reg (stage r k) 4 = sp - num 96 + 8)
    (top : memLoad (r.state k).cpu.external sp 64 = ret) (low : ret.toNat < 2^32)
    (ok : reg (stage r k) 0 = 0) :
    ∃ l, Reached r l root ret ∧ reg (stage r l) 4 = sp + 8 ∧
      reg (stage r l) 0 = reg (stage r k) 15 ∧
      fileOffset (r.state l).cpu.external file = reg (stage r k) 12 ∧
      Flow r k l (Edit.contains (.offset file)) := by
  let mask := Edit.contains (.offset file)
  have a := beginSegment mask h map
  have b := a.next o i2045ba rfl trivial
  have c := b.next o i2045bd rfl trivial
  have d := c.next o i2045c4 rfl trivial
  have e := d.next o i2045c7 rfl rfl
  have f := e.next o i2045c9 (by
    change (if !((reg (stage r k) 0 &&& reg (stage r k) 0) == 0) then
      0x2045d4 else 0x2045c9) = 0x2045c9
    rw [ok]; rfl) (areaRead slot rfl)
  have z := f.next o i2045cd rfl (by
    change WritableBytes _ (memLoad (r.state k).cpu.external (savedOfile r k) 64 + 16) 8 (locked mask)
    rw [which]
    apply areaWrite offset rfl
    intro i hi
    have bd := ofileAddr_bounds file
    have off : (ofileAddr file + 16).toNat = (ofileAddr file).toNat + 16 :=
      Pipes.small_add (i := 16) (by omega)
    unfold mask Edit.contains
    rw [offset.1.addr hi,off]
    omega)
  have t := z.next o i2045d1 rfl trivial
  have post (x : Word) (lt : x.toNat < 0x1600000) :
      (r.state (k+7)).cpu.external[x]? = (memStore (r.state k).cpu.external (ofileAddr file + 16)
        (reg (stage r k) 12))[x]? := by
    rw [←which]
    exact t.model.mem x (.inl lt)
  have stable : memLoad (r.state (k+7)).cpu.external sp 64 = ret := by
    refine (flowMemLoadEq t.flow sp 64 w.hi ?_).trans top
    intro j hj touch
    have := editBounds touch
    have := w.lo
    have := w.hi
    have := Pipes.small_add (a := sp) (i := j) (by omega)
    omega
  obtain ⟨l,pc,done,rv,flow⟩ := dentLeave o t.reach t.map (w.move t.flow)
    ((t.model.regs 4).trans rsp) stable low
  refine ⟨_,pc,done,rv.trans (t.model.regs 0),?_,t.flow.trans (flow.allow fun _ h => False.elim h)⟩
  exact (flowMemLoadEq flow (ofileAddr file + 16) 64 offset.2 (fun _ _ => id)).trans
    (memLoad_after_store_self post offset.2 (by decide) (by decide))

open Startup Startup.Window Transfer
open _root_.JobChannel.Harness (chunkMax)

private def recAddr (j : Nat) := Pipes.scratch (72*j)
private def recIndex (j : Nat) := num j <<< 3

private theorem recPos (h : j < 56) : (recAddr j).toNat = 0x629980 + 72*j :=
  Pipes.scratchVal (by unfold chunkMax; omega)

private theorem recOff (j : Nat) : recIndex j + (recIndex j <<< 3) = num (72*j) := by
  apply BitVec.eq_of_toNat_eq
  simp only [recIndex,num,BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  omega

private theorem recFields (j : Nat) :
    dentStart (recIndex j) = recAddr j ∧ dentLen (recIndex j) = recAddr j + 8 ∧
    dentType (recIndex j) = recAddr j + 10 := by
  unfold dentStart dentLen dentType recAddr Pipes.scratch
  rw [recOff,BitVec.add_comm (0x629980 : Word) (BitVec.ofNat 64 _)]
  simp only [BitVec.add_assoc]
  exact ⟨rfl,rfl,rfl⟩

private theorem combineImage
    (a : ImageAt m (linear x) xs) (e : y = x+num xs.length) (b : ImageAt m (linear y) ys) :
    ImageAt m (linear x) (xs ++ ys) := by
  intro j hj
  rw [List.length_append] at hj
  by_cases lt : j < xs.length
  · rw [a _ lt,keyByte,keyByte,List.getElem?_append_left lt]
  have addr : linear x j = linear y (j-xs.length) := by
    rw [e,linear,linear,BitVec.add_assoc,num_add,Nat.add_sub_of_le (by omega)]
  rw [addr,b _ (by omega),keyByte,keyByte,List.getElem?_append_right (by omega)]

private theorem imageByte (b : Byte) (h : ImageAt m (linear a) xs)
    (len : xs.length ≤ 4096) :
    ImageAt (memStore m (a+num xs.length) b) (linear a) (xs ++ [b]) := by
  have e : leBytes b = [b] := by
    change [(b >>> 0).setWidth 8] = _
    simp
  rw [←e]; exact imageAdd b h (by omega)

private theorem dentNameLoop {s : View} {n : Nat} (pc : s.pc = 0x204570)
    (data : Data s.ram) (lt : i < 256) (nm : NameBytes s.ram i xs)
    (off : s.g 0+0x222ae0 = base i) (dstEq : s.g 3+0x62998b = dst)
    (lo : 0x629980 ≤ dst.toNat) (hi : dst.toNat+61 ≤ 0x62a980)
    (cx : s.g 1 = num n) (le : n ≤ xs.length) (short : n < 60)
    (done : ∀ t < n, atByte s.ram dst t = keyByte xs t) :
    ∃ t, Steps (RangeMask dst xs.length) s t ∧ t.pc = 0x204450 ∧
      ImageAt t.ram (linear dst) xs ∧ ∀ r, r ≠ 1 → r ≠ 2 → t.g r = s.g r := by
  have fit := nm.len
  have adr : s.g 0 + (s.g 1 <<< 0) + 0x222b08 = name i + num n := by
    rw [cx,BitVec.shiftLeft_zero,BitVec.add_assoc,BitVec.add_comm (num n),←BitVec.add_assoc]
    exact congrArg (· + num n) (addField off 40 (by decide))
  let ch := ((memLoad s.ram (s.g 0 + (s.g 1 <<< 0) + 0x222b08) 8).setWidth 32).setWidth 64
  have z := Steps.refl (RangeMask dst xs.length) s
  have a := z.next i204570 pc (by
    change Readable s (s.g 0 + (s.g 1 <<< 0) + 0x222b08) 1
    rw [adr]; exact readChar data rfl (nameOk lt) (by omega))
  have b := a.next i204578 rfl trivial
  have c := b.next i20457a rfl rfl
  have br : (if (ch.setWidth 8 &&& ch.setWidth 8) == 0 then 0x204450#64 else 0x204580) =
      (if atByte s.ram (name i) n = 0 then 0x204450 else 0x204580) := by
    unfold ch; rw [trimByte,adr]; simp [atByte]; rfl
  by_cases stop : n = xs.length
  · subst n
    refine ⟨_,c,br.trans (ite_eq_left (nm.last short)),done,?_⟩
    intro r _ h
    change put s.g 2 ch r = _
    rw [put,ite_eq_right h]
  have nj : n < xs.length := by omega
  have e : atByte s.ram (name i) n = keyByte xs n := nm.bytes n nj
  have pos := displaced dst n (by omega)
  have dAdr : s.g 3 + (s.g 1 <<< 0) + 0x62998b = dst+num n := by
    rw [cx,BitVec.shiftLeft_zero,BitVec.add_assoc,BitVec.add_comm (num n),←BitVec.add_assoc,dstEq]
  have d := c.next i204580 (br.trans (ite_eq_right (fun h => nm.clean n nj (e.symm.trans h)))) (by
    change WritableBytes _ (s.g 3 + (s.g 1 <<< 0) + 0x62998b) 1 _
    rw [dAdr]; exact dataWrite data rfl (by omega) (by omega) (fun _ a b => ⟨by omega,by omega⟩))
  have f := d.next i204587 rfl trivial
  have g := f.next i20458a rfl trivial
  have h := g.next i20458e rfl rfl
  let v := i20458e.step (i20458a.step (i204587.step (i204580.step
    (i20457a.step (i204578.step (i204570.step s))))))
  have mem : v.ram = memStore s.ram (dst+num n) (keyByte xs n) := by
    change memStore s.ram (s.g 3 + (s.g 1 <<< 0) + 0x62998b) (ch.setWidth 8) = _
    have ce : ch.setWidth 8 = keyByte xs n := by unfold ch; rw [trimByte,adr]; exact e
    rw [dAdr,ce]
  have keep (r : Gpr) (h : r ≠ 1) (k : r ≠ 2) : v.g r = s.g r := by
    change put (put s.g 2 ch) 1 _ r = _
    rw [put,ite_eq_right h,put,ite_eq_right k]
  have inc : v.g 1 = num (n+1) := by change s.g 1+1 = _; rw [cx,num_inc]
  have branch : v.pc = if n+1 = 60 then 0x204590 else 0x204570 := by
    change (if !(condHolds 4 (cmpSpec (v.g 1) (60#64))) then 0x204570#64 else 0x204590) = _
    rw [inc,condHolds_4,cmpSpec_ZF]
    have e : num (n+1) = 60#64 ↔ n+1 = 60 := by
      rw [←BitVec.toNat_inj,num_small (by omega)]; rfl
    simp [e]
  have more : ∀ x < n+1, atByte v.ram dst x = keyByte xs x := by
    rw [mem]; exact copyPrefix nj done rfl (by omega)
  by_cases full : n+1 = 60
  · have last := h.next i204590 (branch.trans (ite_eq_left full)) trivial
    rw [show n+1 = xs.length by omega] at more
    exact ⟨_,last,rfl,more,keep⟩
  have nm' : NameBytes v.ram i xs := by
    rw [mem]; exact nm.move lt (storeTables (by omega) (by omega))
  obtain ⟨t,z,pc',img,saved⟩ := dentNameLoop (s := v) (branch.trans (ite_eq_right full))
    data.store lt nm' off dstEq lo hi inc (by omega) (by omega) more
  exact ⟨_,h.trans z,pc',img,fun r a b => (saved r a b).trans (keep r a b)⟩
termination_by xs.length-n

private theorem clearRecord (pc : s.pc = 0x204513) (w : Workspace s.ram (s.g 4))
    (lt : j < 56) (addr : s.g 7 = recAddr j) (size : s.g 2 = 72) (zero : (s.g 6).setWidth 8 = 0) :
    ∃ t, Steps (fun x => StackPart (s.g 4) x ∨ RangeMask (recAddr j) 72 x) s t ∧
      t.pc = 0x204518 ∧ t.g 4 = s.g 4 ∧ t.g 5 = s.g 5 ∧
      t.g 3 = s.g 3 ∧ t.g 13 = s.g 13 ∧ t.g 14 = s.g 14 ∧ t.g 15 = s.g 15 ∧
      (∀ k < 72, atByte t.ram (recAddr j) k = 0) := by
  have lo := w.low
  have hi := w.high
  have e := sub8_toNat (a := s.g 4) (by omega)
  have f := sub8_toNat (a := s.g 4-8) (by omega)
  have a := Steps.refl (StackPart (s.g 4)) s
  have a5 := a.next i204513 pc (pushSlot w rfl (by omega) (by omega))
  have a6 := a5.next i206ef0 rfl (pushSlot w.store rfl
    (by change _ ≤ (s.g 4-8-8).toNat; omega) (by change (s.g 4-8-8).toNat + 8 ≤ _; omega))
  have a7 := a6.next i206ef1 rfl trivial
  have a8 := a7.next i206ef4 rfl trivial
  have a9 := a8.next i206ef7 rfl trivial
  have a10 := a9.next i206efa rfl rfl
  have a11 := a10.next i206efc (by
    change (if ((s.g 2 &&& s.g 2) == 0) then 0x206f0c else 0x206efc) = (0x206efc : Word)
    rw [size]; rfl) trivial
  have a12 := a11.next i206efe rfl trivial
  let m := pushPair s.ram (s.g 4) (s.g 5) 0x204518
  have ws : Workspace m (s.g 4) := w.store.store
  have bp : memLoad m (s.g 4-8-8) 64 = s.g 5 := memLoad_memStore _ _ (by decide) (by decide) _
  have top : memLoad m (s.g 4-8) 64 = 0x204518 := by
    unfold m pushPair
    rw [apart _ (by omega) (by omega) (by omega)]
    exact memLoad_memStore _ _ (by decide) (by decide) _
  have clear (q : Word) : ((q.setWidth 32) ^^^ (q.setWidth 32)).setWidth 64 = 0 := by simp
  let v := i206efe.step (i206efc.step (i206efa.step (i206ef7.step (i206ef4.step (i206ef1.step
    (i206ef0.step (i204513.step s)))))))
  have := recPos lt
  obtain ⟨t,z,q,ptr,bp',keep,bytes⟩ := zeroReturn (s := v) (n := 72) rfl ws rfl bp top
    (by decide) addr size zero (clear (s.g 1)) (by decide) (by decide) (by omega) (by omega)
  exact ⟨_,(a12.weaken (fun _ a => Or.inl a)).trans (z.weaken fun _ b => Or.inr b),q,ptr,bp',
    keep 3 (by decide) (by decide) (by decide),keep 13 (by decide) (by decide) (by decide),
    keep 14 (by decide) (by decide) (by decide),keep 15 (by decide) (by decide) (by decide),bytes⟩

private def recHead (m : Ram) (i : Nat) :=
  leBytes (ino m i) ++ leBytes (72#16) ++
    [if mode m i &&& 0xf000 = 0x4000 then (4 : Byte) else 8]

private theorem tagEq (bits : Dword) :
    let kind := (((bits.setWidth 64).setWidth 32) &&& (0xf000#32)).setWidth 64
    let cond := condHolds 4 (cmpSpec (kind.setWidth 32) 0x4000#32)
    let y := mergeGPR 8 (if !cond then 1#8 else 0#8) kind
    let z := mergeGPR 8 ((y.setWidth 8) <<< 2) y
    (mergeGPR 8 ((z.setWidth 8) + 4) z).setWidth 8 =
      (if bits &&& 0xf000#32 = 0x4000#32 then 4 else 8) := by
  dsimp only
  simp only [lowByte,lo_of_setWidth64,condHolds_4,cmpSpec_ZF]
  by_cases h : bits &&& 0xf000#32 = 0x4000#32
  · rw [beq_iff_eq.mpr h,ite_eq_left h]; rfl
  rw [beq_eq_false_iff_ne.mpr h,ite_eq_right h]; rfl

private theorem recHeadLen (m : Ram) (i : Nat) : (recHead m i).length = 11 := by
  simp only [recHead,List.length_append,leLen,List.length_cons,List.length_nil]

private theorem recWrite (data : Data s.ram) (lt : j < 56) (off : Nat)
    (eq : x = recAddr j+num off) (limit : off+n ≤ 11) :
    WritableBytes s x n (locked (RangeMask (recAddr j) 11)) := by
  have := recPos lt
  have loc : x.toNat = (recAddr j).toNat + off := by rw [eq,displaced _ _ (by omega)]
  exact dataWrite data rfl (by omega) (by omega) (fun _ l h => ⟨by omega,by omega⟩)

private theorem dentHeader (pc : s.pc = 0x204518) (data : Data s.ram) (eq : SameTables m s.ram)
    (lt : i < 256) (idx : s.g 15 = num i) (slot : j < 56) (atRow : s.g 13 = recIndex j) :
    ∃ t, Steps (RangeMask (recAddr j) 11) s t ∧ t.pc = 0x204570 ∧ t.g 1 = 0 ∧
      t.g 0 + 0x222ae0 = base i ∧ t.g 12 = ino m i ∧ t.g 3 = s.g 3 ∧
      t.g 4 = s.g 4 ∧ t.g 5 = s.g 5 ∧ t.g 14 = s.g 14 ∧ t.g 15 = s.g 15 ∧
      ImageAt t.ram (linear (recAddr j)) (recHead m i) := by
  have bd := baseNat lt
  have pos := recPos slot
  let off := strideAt (((s.g 15).setWidth 32).setWidth 64)
  have addr : off+0x222ae0 = base i := slotAddr lt (by rw [idx,trimIndex lt])
  have mo : off+0x222af0 = base i+16 := addField addr 16 (by decide)
  have a16 : (off+0x222af0).toNat = (base i).toNat+16 := by rw [mo]; exact displaced _ 16 (by omega)
  have head : dentStart (s.g 13) = recAddr j := by rw [atRow,(recFields j).1]
  have len : dentLen (s.g 13) = recAddr j+8 := by rw [atRow,(recFields j).2.1]
  have tag : dentType (s.g 13) = recAddr j+10 := by rw [atRow,(recFields j).2.2]
  have lenPos : (dentLen (s.g 13)).toNat = (recAddr j).toNat+8 := by
    rw [len]; exact displaced _ 8 (by omega)
  have hp := congrArg BitVec.toNat head
  let id := memLoad s.ram (off+0x222ae0) 64
  let m1 := memStore s.ram (dentStart (s.g 13)) id
  let m2 := memStore m1 (dentLen (s.g 13)) (72#16)
  let bits := memLoad m2 (off+0x222af0) 32
  have idEq : id = ino m i := by
    unfold id; rw [addr]; exact eq.get _ _ (by omega) (by omega)
  have bitsEq : bits = mode m i := by
    unfold bits m2 m1
    rw [apart _ (by omega) (by omega) (by omega),apart _ (by omega) (by omega) (by omega),mo]
    exact eq.node lt 16 32 (by decide)
  have z := Steps.refl (RangeMask (recAddr j) 11) s
  have a := z.next i204518 pc trivial
  have b := a.next i20451b rfl trivial
  have c := b.next i204522 rfl (by
    change Readable _ (off+0x222ae0) 8
    rw [addr]; exact data.rd rfl (by omega) (by omega))
  have d := c.next i204529 rfl (recWrite data slot 0 (head.trans (BitVec.add_zero _).symm) (by decide))
  have e := d.next i204531 rfl (recWrite data.store slot 8 len (by decide))
  have f := e.next i20453c rfl (by
    change Readable _ (off+0x222af0) 4
    exact data.store.store.rd rfl (by omega) (by omega))
  have g := f.next i204542 rfl trivial
  have h := g.next i204547 rfl trivial
  have k := h.next i204549 rfl trivial
  have l := k.next i20454f rfl rfl
  have u := l.next i204552 rfl trivial
  have v := u.next i204555 rfl trivial
  have t := v.next i204558 rfl (recWrite data.store.store slot 10 tag (by decide))
  have r := t.next i204560 rfl trivial
  have y := r.next i204562 rfl trivial
  have zero (x : Word) : ((x.setWidth 32) ^^^ (x.setWidth 32)).setWidth 64 = 0 := by simp
  refine ⟨_,y,rfl,zero _,addr,idEq,rfl,rfl,rfl,rfl,rfl,?_⟩
  let kind := (((bits.setWidth 64).setWidth 32) &&& (0xf000#32)).setWidth 64
  let cond := condHolds 4 (cmpSpec (kind.setWidth 32) 0x4000#32)
  let y' := mergeGPR 8 (if !cond then 1#8 else 0#8) kind
  let z' := mergeGPR 8 ((y'.setWidth 8) <<< 2) y'
  let value := (mergeGPR 8 ((z'.setWidth 8) + 4) z').setWidth 8
  change ImageAt (memStore m2 (dentType (s.g 13)) value) _ _
  have ve : value = (if mode m i &&& 0xf000 = 0x4000 then (4 : Byte) else 8) := by
    apply (tagEq bits).trans; rw [bitsEq]; rfl
  have nil : ImageAt s.ram (linear (recAddr j)) [] := fun _ h => False.elim (Nat.not_lt_zero _ h)
  have ids := imageAdd (ino m i) nil (by decide)
  have sizes := imageAdd (72#16) ids (by simp only [List.length_append,leLen]; decide)
  have txt := imageByte value sizes (by simp only [List.length_append,leLen]; decide)
  simp only [List.nil_append,List.length_append,List.length_nil,leLen,show num 0 = 0#64 by decide,BitVec.add_zero,ve] at txt
  unfold m2 m1
  rw [head,len,tag,idEq,ve]
  exact txt

private theorem finishRecord (pc : s.pc = 0x204518) (data : Data s.ram) (eq : SameTables m s.ram)
    (lt : i < 256) (idx : s.g 15 = num i) (slot : j < 56) (atRow : s.g 13 = recIndex j)
    (off : s.g 3 = num (72*j)) (zero : ∀ n < 72, atByte s.ram (recAddr j) n = 0)
    (real : Realized s) :
    ∃ u, Steps (RangeMask (recAddr j) 72) s u ∧ u.pc = 0x204450 ∧ u.g 12 = ino m i ∧
      u.g 4 = s.g 4 ∧ u.g 5 = s.g 5 ∧ u.g 14 = s.g 14 ∧ u.g 15 = s.g 15 ∧
      ImageAt u.ram (linear (recAddr j)) (record m i) := by
  obtain ⟨t,y,q,cx,ax,id,r3,r4,r5,r14,r15,hdr⟩ := dentHeader pc data eq lt idx slot atRow
  have f := effect real y
  have pos := recPos slot
  have eq' := f.tables eq (fun _ h => by have := h.1; omega)
  let dst := recAddr j + num 11
  have dv : dst.toNat = (recAddr j).toNat+11 := displaced _ 11 (by omega)
  have de : t.g 3 + 0x62998b = dst := by
    rw [r3,off]
    unfold dst recAddr Pipes.scratch
    rw [BitVec.add_comm (0x629980 : Word) (BitVec.ofNat 64 _),BitVec.add_assoc]
    rfl
  let nm := nodeName m i
  have fit : nm.length ≤ 60 := name_length m i
  obtain ⟨u,z,done,img,keep⟩ := dentNameLoop (n := 0) q (f.data data) lt ((inodeName m i).move lt eq')
    ax de (by omega) (by omega) cx (by omega) (by decide) (by intro x h; omega)
  have g := effect f.real z
  have joined : Steps (RangeMask (recAddr j) 72) s u := by
    exact (y.weaken (fun _ h => ⟨h.1,by have := h.2; omega⟩)).trans
      (z.weaken (fun _ h => by unfold RangeMask at h ⊢; unfold nm at fit; omega))
  refine ⟨_,joined,done,(keep 12 (by decide) (by decide)).trans id,
    (keep 4 (by decide) (by decide)).trans r4,(keep 5 (by decide) (by decide)).trans r5,
    (keep 14 (by decide) (by decide)).trans r14,(keep 15 (by decide) (by decide)).trans r15,?_⟩
  have saved : ImageAt u.ram (linear (recAddr j)) (recHead m i) := by
    intro k h
    have l := h
    rw [recHeadLen] at l
    have loc : (linear (recAddr j) k).toNat = (recAddr j).toNat+k := displaced _ _ (by omega)
    exact (byteEq (g.frame _ (by omega) (fun h => by have := h.1; omega))).trans (hdr k h)
  have all : ImageAt u.ram (linear (recAddr j)) (recHead m i ++ nm) :=
    combineImage saved (by rw [recHeadLen]) img
  have append : (recHead m i ++ nm).length = 11+nm.length := by rw [List.length_append,recHeadLen]
  apply combineImage all rfl (ys := List.replicate (61-nm.length) 0)
  intro k h
  rw [List.length_replicate] at h
  have loc := displaced (recAddr j) (11+nm.length+k) (by omega)
  have bar : (linear (recAddr j) (11+nm.length+k)).toNat = (recAddr j).toNat+(11+nm.length+k) := loc
  rw [append,linear,BitVec.add_assoc,num_add]
  have e : atByte u.ram (recAddr j) (11+nm.length+k) = 0 := by
    refine Eq.trans ?_ (zero (11+nm.length+k) (by omega))
    apply byteEq
    refine (g.frame (recAddr j + num (11+nm.length+k)) (by omega) ?_).trans
      (f.frame _ (by omega) (fun h => by have := h.2; omega))
    intro hit
    have up := hit.2
    change _ < dst.toNat + nm.length at up
    omega
  exact e.trans (by simp [keyByte,h])

private def RecordWrites (sp : Word) (j : Nat) (x : Word) :=
  (0x1200000 ≤ x.toNat ∧ x.toNat < sp.toNat-80) ∨ RangeMask (recAddr j) 72 x

private theorem dentSpill (pc : s.pc = 0x2044ea) (w : Window s.ram sp)
    (data : Data s.ram) (bp : s.g 5 = sp-8) (ptr : s.g 4 = sp-num 96+8)
    (cur : s.g 7 = num j) :
    ∃ v, Steps (RecordWrites sp j) s v ∧ v.pc = 0x204513 ∧ Workspace v.ram (v.g 4) ∧
      v.g 7 = recAddr j ∧ v.g 2 = 72 ∧ (v.g 6).setWidth 8 = 0 ∧
      v.g 4 = s.g 4 ∧ v.g 5 = s.g 5 ∧ v.g 3 = num (72*j) ∧ v.g 13 = recIndex j ∧
      v.g 14 = s.g 14 ∧ v.g 15 = s.g 15 ∧
      memLoad v.ram (s.g 5+0xffffffffffffffb0) 64 = num j := by
  have lo := w.lo
  have hi := w.hi
  have loc := slotNat w bp 80 (by decide) (y := 0xffffffffffffffb0) (by decide)
  have ptrNat : (s.g 4).toNat = sp.toNat-88 := by
    have e : s.g 4 = sp-num 88 := by
      rw [ptr]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
    rw [e,sub_word_toNat (by change 88 ≤ sp.toNat; omega)]; rfl
  have z := Steps.refl (RecordWrites sp j) s
  have a := z.next i2044ea pc (writeArea (frameArea w bp 80 (by decide) (by decide) (by decide))
    rfl (by intro x hit; unfold RangeMask at hit; exact .inl ⟨by omega,by omega⟩))
  have b := a.next i2044ee rfl trivial
  have c := b.next i2044f6 rfl trivial
  have d := c.next i2044fe rfl trivial
  have e := d.next i204501 rfl trivial
  have f := e.next i204509 rfl trivial
  have g := f.next i20450c rfl trivial
  have h := g.next i204511 rfl trivial
  let v := i204511.step (i20450c.step (i204509.step (i204501.step (i2044fe.step
    (i2044f6.step (i2044ee.step (i2044ea.step s)))))))
  let m := memStore s.ram (s.g 5+0xffffffffffffffb0) (s.g 7)
  have ws : Workspace m (s.g 4) :=
    ⟨data.store,by omega,by omega,fun x l h => (storeWindow w).stack x (by omega) (by omega)⟩
  let row := (s.g 7 <<< 3)+0
  have atRow : row = recIndex j := by unfold row; rw [cur,addZero]; rfl
  have rb : ((row <<< 3)+0)+row = num (72*j) := by
    rw [atRow,addZero,BitVec.add_comm,recOff]
  have dst : (row <<< 3)+0x629980+row = recAddr j := by
    rw [BitVec.add_comm _ row,←BitVec.add_assoc,atRow]
    exact (recFields j).1
  have zero : (((s.g 6).setWidth 32 ^^^ (s.g 6).setWidth 32).setWidth 64).setWidth 8 = 0 := by simp
  have saved : memLoad (memStore s.ram (s.g 5+0xffffffffffffffb0) (s.g 7))
      (s.g 5+0xffffffffffffffb0) 64 = num j :=
    (memLoad_memStore _ _ (by decide) (by decide) _).trans cur
  refine ⟨v,h,?_⟩
  simp only [v,i204511,i20450c,i204509,i204501,i2044fe,i2044f6,i2044ee,i2044ea,View.set,
    View.write,put]
  simp only [show (4 : Gpr) ≠ 6 by decide,show (4 : Gpr) ≠ 2 by decide,
    show (4 : Gpr) ≠ 7 by decide,show (4 : Gpr) ≠ 3 by decide,show (4 : Gpr) ≠ 13 by decide,↓reduceIte]
  exact ⟨trivial,ws,dst,rfl,zero,trivial,rfl,rb,atRow,rfl,rfl,saved⟩

private theorem dentRecord (pc : s.pc = 0x2044ea) (real : Realized s) (w : Window s.ram sp)
    (data : Data s.ram) (same : SameTables m s.ram) (bp : s.g 5 = sp-8)
    (ptr : s.g 4 = sp-num 96+8) (idx : s.g 15 = num i) (lt : i < 256)
    (cur : s.g 7 = num j) (slot : j < 56) :
    ∃ t, Steps (RecordWrites sp j) s t ∧ t.pc = 0x204461 ∧ t.g 4 = s.g 4 ∧ t.g 5 = s.g 5 ∧
      t.g 14 = s.g 14 ∧ t.g 7 = num (j+1) ∧ t.g 12 = ino m i ∧
      ImageAt t.ram (linear (recAddr j)) (record m i) := by
  have lo := w.lo
  have hi := w.hi
  have pos := recPos slot
  have loc := slotNat w bp 80 (by decide) (y := 0xffffffffffffffb0) (by decide)
  have ptrNat : (s.g 4).toNat = sp.toNat-88 := by
    have e : s.g 4 = sp-num 88 := by
      rw [ptr]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
    rw [e,sub_word_toNat (by change 88 ≤ sp.toNat; omega)]; rfl
  obtain ⟨v,h,pcV,ws,dst,len,zero,v4,v5,rb,atRow,v14,v15,saved⟩ := dentSpill pc w data bp ptr cur
  obtain ⟨t,y,pc',rsp,bp',r3,r13,r14,r15,empty⟩ := clearRecord pcV ws slot dst len zero
  have move := effect (effect real h).real y
  have span := h.trans (y.weaken (Q := RecordWrites sp j) (by
    rintro x (st|hit)
    · have l := st.2; rw [v4] at l
      exact .inl ⟨st.1,by omega⟩
    exact .inr hit))
  have eff := effect real span
  have eq := eff.tables same (by
    rintro x (st|hit)
    · have := st.1; omega
    have := hit.1; omega)
  have keep : memLoad t.ram (s.g 5+0xffffffffffffffb0) 64 = num j := by
    rw [move.load _ _ (by omega) (by
      rintro x a b (st|hit)
      · have l := st.2; rw [v4] at l
        omega
      unfold RangeMask at hit; omega)]
    exact saved
  obtain ⟨u,f,done,id,rsp',base,dir,index,img⟩ := finishRecord pc' (eff.data data) eq lt
    (r15.trans (v15.trans idx)) slot (r13.trans atRow) (r3.trans rb) empty eff.real
  have ef := effect eff.real f
  have slotEq : u.g 5 = s.g 5 := base.trans (bp'.trans v5)
  have reg : u.g 15 = num i := index.trans (r15.trans (v15.trans idx))
  have save : memLoad u.ram (u.g 5+0xffffffffffffffb0) 64 = num j := by
    rw [slotEq,ef.load _ _ (by omega) (by intro x a b hit; unfold RangeMask at hit; omega),keep]
  have front := span.trans (f.weaken (fun _ h => Or.inr h))
  have l1 := front.next i204450 done (areaRead
    (frameArea (ef.window (eff.window w)) (slotEq.trans bp) 80 (by decide) (by decide) (by decide)) rfl)
  have l2 := l1.next i204454 rfl trivial
  have l3 := l2.next i204457 rfl trivial
  have l4 := l3.next i20445b rfl rfl
  have ne : (u.g 15).setWidth 32 ≠ 0xffffffff#32 := by rw [reg,narrowIndex lt]; exact active32 lt
  exact ⟨_,l4,nextByNe ne,rsp'.trans (rsp.trans v4),slotEq,dir.trans (r14.trans v14),
    (congrArg (· + 1) save).trans (num_inc j),id,img⟩

private theorem SameTables.next (h : SameTables m m') (d : Dword) (off : Word) :
    nextChild m' d off = nextChild m d off := by
  have ids (i : Nat) (l : i < 256) : ino m' i = ino m i := by
    have := baseNat l; exact h.get _ _ (by omega) (by omega)
  have candidates (i : Nat) (l : i < 256) : candidate m' d off i = candidate m d off i := by
    have lk : links m' i = links m i := h.node l 28 32 (by decide)
    have up : Spec.parent m' i = Spec.parent m i := h.node l 24 32 (by decide)
    unfold candidate isChild
    rw [ids _ l,lk,up]
  suffices ∀ n i, i+n ≤ 256 →
      leastId m' d off i n = leastId m d off i n ∧
      ∀ j, leastId m d off i n = some j → j < 256 from (this 255 1 (by decide)).1
  intro n
  induction n with
  | zero => exact fun _ _ => ⟨rfl,fun _ h => by contradiction⟩
  | succ n ih =>
    intro i bound
    obtain ⟨eq,lt⟩ := ih (i+1) (by omega)
    rw [leastId,leastId,eq,candidates _ (by omega)]
    cases e : leastId m d off (i+1) n with
    | none =>
      exact ⟨rfl,fun j he => by split at he <;> first | contradiction | cases he; omega⟩
    | some j =>
      have l := lt j e
      dsimp only
      rw [ids _ l,ids i (by omega)]
      refine ⟨rfl,?_⟩
      intro k he
      split at he
      · split at he <;> cases he <;> omega
      cases he; omega

private def PageWrites (sp : Word) (start : Nat) (x : Word) :=
  (0x1200000 ≤ x.toNat ∧ x.toNat < sp.toNat-80) ∨
    (0x629980+72*start ≤ x.toNat ∧ x.toNat < 0x62a980)

private theorem pageTables (w : Window (r.state k).cpu.external sp) (same : SameTables m (r.state k).cpu.external)
    (fl : Flow r k l (PageWrites sp j)) : SameTables m (r.state l).cpu.external := by
  have _ := w.hi
  intro x hit
  have := hit.2
  exact (fl.frame x (.inl (by omega)) (by unfold PageWrites; omega)).trans (same x hit)

private theorem pageWord (fl : Flow r k l (PageWrites sp j))
    (lo : sp.toNat-80 ≤ x.toNat) (hi : x.toNat+8 ≤ 0x1600000) (w : Window m sp) :
    memLoad (r.state l).cpu.external x 64 = memLoad (r.state k).cpu.external x 64 := by
  have := w.lo
  apply flowMemLoadEq fl x 64 hi
  intro i lt
  have := Pipes.small_add (a := x) (i := i) (by omega)
  unfold PageWrites; omega

private theorem rowAllow (sp : Word) (l : j < 56) (x : Word) (h : RecordWrites sp j x) :
    PageWrites sp j x := by
  have := recPos l
  rcases h with h|h
  · exact .inl h
  unfold RangeMask at h
  exact .inr ⟨by omega,by omega⟩

private theorem pageMore (x : Word) (h : PageWrites sp (j+1) x) : PageWrites sp j x := by
  unfold PageWrites at *
  omega

private theorem pageJoin {u : Nat} (slot : j < 56)
    (fl : Flow r k u (PageWrites sp (j+1))) (first : ImageAt (r.state k).cpu.external (linear (recAddr j)) (record m i))
    (rest : ImageAt (r.state u).cpu.external (linear (recAddr (j+1))) (pack m is)) :
    ImageAt (r.state u).cpu.external (linear (recAddr j)) (pack m (i::is)) := by
  have pos := recPos slot
  have saved : ImageAt (r.state u).cpu.external (linear (recAddr j)) (record m i) := by
    intro n h
    have lt := h
    rw [record_size] at lt
    have loc : (linear (recAddr j) n).toNat = (recAddr j).toNat+n := displaced _ _ (by omega)
    exact (byteEq (fl.frame _ (.inl (by omega)) (by unfold PageWrites; omega))).trans (first _ h)
  apply combineImage saved _ rest
  rw [record_size,recAddr,recAddr,Pipes.scratch,Pipes.scratch,BitVec.add_assoc]
  change _ = (0x629980 : Word) + (num (72*j) + num 72)
  rw [num_add,Nat.mul_add,Nat.mul_one]
  rfl

private theorem pageLoop (o : Ordinary r) (dir : Dword) (n : Nat) (off : Word)
    (h : Reached r k root 0x204461) (map : Direct.Mapped r k root)
    (w : Window (r.state k).cpu.external sp) (data : Data (r.state k).cpu.external)
    (same : SameTables m (r.state k).cpu.external)
    (ptr : reg (stage r k) 4 = sp-num 96+8) (bp : reg (stage r k) 5 = sp-8)
    (cur : reg (stage r k) 7 = num j) (idx : (reg (stage r k) 14).setWidth 32 = dir)
    (last : reg (stage r k) 12 = off) (fit : j+n ≤ 56)
    (cap : memLoad (r.state k).cpu.external (reg (stage r k) 5+0xffffffffffffffb8) 64 = num (j+n)) :
    let page := enumerate m dir off n
    ∃ l, Reached r l root 0x20459d ∧ reg (stage r l) 4 = sp-num 96+8 ∧
      reg (stage r l) 5 = sp-8 ∧ reg (stage r l) 7 = num (j+page.1.length) ∧
      reg (stage r l) 12 = page.2 ∧ ImageAt (r.state l).cpu.external (linear (recAddr j)) (pack m page.1) ∧
      Flow r k l (PageWrites sp j) := by
  induction n generalizing k j off with
  | _ =>
    have a := beginSegment (fun _ => False) h map
    have b := a.next o i204461 rfl (areaRead (frameArea w bp 72 (by decide) (by decide) (by decide)) rfl)
    have c := b.next o i204465 rfl rfl
    have phase : reg (stage r (k+2)) 4 = sp-num 96+8 := (c.model.regs 4).trans ptr
    have baseP : reg (stage r (k+2)) 5 = sp-8 := (c.model.regs 5).trans bp
    have read : reg (stage r (k+2)) 7 = num j := (c.model.regs 7).trans cur
    have old : reg (stage r (k+2)) 12 = off := (c.model.regs 12).trans last
    first
    | have e : Reached r (k+2) root 0x20459d := c.dest (by
        change (if condHolds 3 (cmpSpec (reg (stage r k) 7) (memLoad (r.state k).cpu.external
          (reg (stage r k) 5+0xffffffffffffffb8) 64)) then 0x20459d#64 else 0x20446b) = _
        rw [cur,cap,Nat.add_zero,condHolds_3]
        change (if !decide ((num j).toNat < (num j).toNat) then 0x20459d#64 else 0x20446b) = _
        simp)
      exact ⟨_,e,phase,baseP,read,old,fun _ h => by contradiction,c.flow.allow (fun _ h => False.elim h)⟩
    | rename_i n ih
      have e : Reached r (k+2) root 0x20446b := c.dest (by
        change (if condHolds 3 (cmpSpec (reg (stage r k) 7) (memLoad (r.state k).cpu.external
          (reg (stage r k) 5+0xffffffffffffffb8) 64)) then 0x20459d#64 else 0x20446b) = _
        rw [cur,cap,condHolds_3]
        change (if !decide ((num j).toNat < (num (j+n.succ)).toNat) then 0x20459d#64 else 0x20446b) = _
        rw [num_small (by omega),num_small (by omega),decide_eq_true (by omega)]; rfl)
      have di : (reg (stage r (k+2)) 14).setWidth 32 = dir :=
        (congrArg (BitVec.setWidth 32) (c.model.regs 14)).trans idx
      have st := pageTables (j := j) w same (c.flow.allow (fun _ h => False.elim h))
      have scan := getdents_next o e c.map (data.move c.flow)
      dsimp only at scan
      rw [di,old,st.next] at scan
      obtain ⟨u,pc,best,_,keep,f,_⟩ := scan
      have seg := c.flow.trans f
      have mp := seg.mapped map (fun _ _ => id)
      have p := (keep 4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans phase
      have q := (keep 5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans baseP
      have r7 := (keep 7 (by decide) (by decide) (by decide) (by decide) (by decide)).trans read
      have r12 := (keep 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans old
      have r14 := (congrArg (BitVec.setWidth 32)
        (keep 14 (by decide) (by decide) (by decide) (by decide) (by decide))).trans di
      dsimp only
      rw [enumerate]
      cases selected : nextChild m dir off with
      | none =>
        rw [selected,ite_eq_left rfl] at pc
        rw [selected] at best
        have x := beginSegment (fun _ => False) pc mp
        have y := x.next o i204457 rfl trivial
        have z := y.next o i20445b rfl rfl
        have val : (reg (stage r u) 15).setWidth 32 = 0xffffffff#32 := by rw [best]; rfl
        exact ⟨_,z.dest (nextByEq val),(z.model.regs 4).trans p,(z.model.regs 5).trans q,
          (z.model.regs 7).trans r7,(z.model.regs 12).trans r12,fun _ h => by contradiction,
          (seg.trans z.flow).allow (fun _ h => False.elim h)⟩
      | some i =>
        rw [selected,ite_eq_right (by simp)] at pc
        rw [selected] at best
        have min := next_child_minimum m dir off
        rw [selected] at min
        have slot : j < 56 := by omega
        have before : Flow r k u (PageWrites sp j) := seg.allow (fun _ h => False.elim h)
        let s := Code.initial r u 0x2044ea
        obtain ⟨t,steps,dest,rsp,base,which,next,id,img⟩ := dentRecord (s := s) (i := i) rfl
          ⟨_,_,_,o,pc,mp,beginView⟩ (w.move seg) (data.move seg) (pageTables w same before)
          q p best min.2.1 r7 slot
        obtain ⟨a,y⟩ := steps.run o pc mp beginView
        have all := before.trans (y.flow.allow (rowAllow sp slot))
        have bp' := (y.model.regs 5).trans (base.trans q)
        have limit : memLoad (r.state a).cpu.external (reg (stage r a) 5+0xffffffffffffffb8) 64 =
            num (j+1+n) := by
          have := w.lo
          have := w.hi
          have := slotNat w bp 72 (by decide) (y := 0xffffffffffffffb8) (by decide)
          rw [bp',←bp,pageWord all (by omega) (by omega) w,cap,show j+1+n = j+n.succ by omega]
        have made : ImageAt (r.state a).cpu.external (linear (recAddr j)) (record m i) := by
          intro u hu
          have l := hu
          rw [record_size] at l
          have := recPos slot
          have loc : (linear (recAddr j) u).toNat = (recAddr j).toNat+u := displaced _ _ (by omega)
          exact (byteEq (y.model.mem _ (.inl (by omega)))).trans (img u hu)
        obtain ⟨l,dst,ptr',bp'',num',endId,rest,fl⟩ := ih (j := j+1) (ino m i)
          (y.dest dest) y.map (w.move all) (data.move all) (pageTables w same all)
          ((y.model.regs 4).trans (rsp.trans p)) bp' ((y.model.regs 7).trans next)
          ((congrArg (BitVec.setWidth 32) ((y.model.regs 14).trans which)).trans r14)
          ((y.model.regs 12).trans id) (by omega) limit
        refine ⟨_,dst,ptr',bp'',?_,endId,pageJoin slot fl made rest,all.trans (fl.allow pageMore)⟩
        dsimp only
        rw [num',List.length_cons,show ∀ x : Nat, j+1+x = j+(x+1) by intro; omega]

private theorem dentStart (o : Ordinary r) (h : Reached r k root 0x2043b0)
    (map : Direct.Mapped r k root) (w : Window (r.state k).cpu.external (reg (stage r k) 4))
    (cap : LowArea (r.state k).cpu.external (fsFlag r k) 4)
    (on : memLoad (r.state k).cpu.external (fsFlag r k) 32 ≠ 0) :
    let sp := reg (stage r k) 4
    ∃ l, Reached r l root 0x2043d1 ∧ reg (stage r l) 4 = sp - num 96 + 8 ∧
      reg (stage r l) 5 = sp-8 ∧ reg (stage r l) 15 = reg (stage r k) 1 ∧
      reg (stage r l) 7 = reg (stage r k) 7 ∧ reg (stage r l) 6 = reg (stage r k) 6 ∧
      reg (stage r l) 2 = reg (stage r k) 2 ∧ Flow r k l (StackPart sp) := by
  let sp := reg (stage r k) 4
  have z0 := beginSegment (StackPart sp) h map
  have z1 := z0.next o i2043b0 rfl (areaRead cap rfl)
  have z2 := z1.next o i2043b7 rfl rfl
  have z3 := z2.next o i2043bd (nextByNe on) (pushFrame w z2 8 rfl (by decide))
  have z4 := z3.next o i2043be rfl trivial
  have z5 := z4.next o i2043c1 rfl (pushFrame w z4 16 (by
    change sp - 8 - 8 = sp - num 16
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)) (by decide))
  have z6 := z5.next o i2043c3 rfl (pushFrame w z5 24 (by
    change sp - 8 - 8 - 8 = sp - num 24
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)) (by decide))
  have z7 := z6.next o i2043c5 rfl (pushFrame w z6 32 (by
    change sp - 8 - 8 - 8 - 8 = sp - num 32
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)) (by decide))
  have z8 := z7.next o i2043c7 rfl (pushFrame w z7 40 (by
    change sp - 8 - 8 - 8 - 8 - 8 = sp - num 40
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)) (by decide))
  have z9 := z8.next o i2043c9 rfl (pushFrame w z8 48 (by
    change sp - 8 - 8 - 8 - 8 - 8 - 8 = sp - num 48
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)) (by decide))
  have z10 := z9.next o i2043ca rfl trivial
  have z11 := z10.next o i2043ce rfl trivial
  have ptr : sp - 8 - 8 - 8 - 8 - 8 - 8 - 0x28#64 = sp - num 96 + 8 := by
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  exact ⟨_,z11.reach,(z11.model.regs 4).trans ptr,z11.model.regs 5,z11.model.regs 15,
    z11.model.regs 7,z11.model.regs 6,z11.model.regs 2,z11.flow⟩

private theorem fdNum (fd : Fin 32) :
    condHolds 7 (cmpSpec (num fd.val) 0x1f#64) = false := by
  rw [condHolds_7,cmpSpec_ZF,Refine.cmpSpec_CF]
  have lt : (num fd.val).toNat ≤ (0x1f#64).toNat := by
    rw [num_small (by omega)]; exact Nat.le_of_lt_succ fd.isLt
  rcases Nat.lt_or_eq_of_le lt with lt|eq
  · rw [decide_eq_true lt]; rfl
  · rw [BitVec.eq_of_toNat_eq eq]; rfl

private theorem addrFd (who : Fin 16) (fd : Fin 32) :
    Roles.procAddr who + (num fd.val <<< 2) + 0x308 = fdAddr who fd := by
  rw [fdAddr,BitVec.add_assoc]
  apply congrArg (Roles.procAddr who + ·)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,num,BitVec.toNat_ofNat,
    show (0x308 : Word).toNat = 0x308 from rfl]
  omega

private def fdWide (v : BitVec 16) := (v.setWidth 32).setWidth 64
private def fdIndex (v : BitVec 16) := (((fdWide v).setWidth 32) - 1).setWidth 64
private def fdFile (v : BitVec 16) := ((fdIndex v + (fdIndex v <<< 1) + 0) <<< 3) + 0x211d60

private theorem fdValue {v : BitVec 16} (e : v.toNat = file.val+1) :
    condHolds 2 (cmpSpec ((((fdWide v + 0xffffffffffffff7f).setWidth 32).setWidth 64).setWidth 16)
      0xff80#16) = false ∧ fdFile v = ofileAddr file := by
  have eq : v = BitVec.ofNat 16 (file.val+1) := by
    apply BitVec.eq_of_toNat_eq
    rw [e,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [eq]
  exact (show ∀ f : Fin 128,
    let u := BitVec.ofNat 16 (f.val+1)
    condHolds 2 (cmpSpec ((((fdWide u + 0xffffffffffffff7f).setWidth 32).setWidth 64).setWidth 16)
      0xff80#16) = false ∧ fdFile u = ofileAddr f by decide) file

private def clipped (count : Word) : Word :=
  if condHolds 2 (cmpSpec count 0x1000#64) then count else (0x1000#32).setWidth 64

private theorem clipNat (count : Word) : (clipped count).toNat = min count.toNat 4096 := by
  unfold clipped
  rw [condHolds_2,Refine.cmpSpec_CF]
  change (if decide (count.toNat < 4096) then count else (0x1000#32).setWidth 64).toNat = _
  simp only [decide_eq_true_eq]
  split
  · omega
  change 4096 = _
  omega

private theorem divideRecords (x : Nat) (l : x ≤ 4096) :
    x * 0x38e38e38e38e38f / 2^64 = x / 72 := by
  have hq : x / 72 ≤ 56 := by omega
  have bound : 72 * (x / 72) ≤ x := by omega
  have rem : x ≤ 72 * (x / 72) + 71 := by omega
  have lo := Nat.mul_le_mul_right 0x38e38e38e38e38f bound
  have hi := Nat.mul_le_mul_right 0x38e38e38e38e38f rem
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm 72,Nat.mul_assoc] at lo
    exact Nat.le_trans (Nat.mul_le_mul_left _ (by decide : 2^64 ≤ 72*0x38e38e38e38e38f)) lo
  · apply Nat.lt_of_le_of_lt hi
    rw [Nat.add_mul, Nat.mul_comm 72, Nat.mul_assoc, Nat.succ_mul (x / 72),
      show 72 * 0x38e38e38e38e38f = 2^64+56 from by decide, Nat.mul_add, Nat.add_assoc]
    exact Nat.add_lt_add_left (Nat.lt_of_le_of_lt
      (Nat.add_le_add_right (Nat.mul_le_mul_right 56 hq) _) (by decide)) _

private theorem highProductNat {bits : Nat} (x y : BitVec bits) :
    (mulResult x y).2.toNat = x.toNat*y.toNat / 2^bits := by
  simp only [mulResult,BitVec.extractLsb'_toNat,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]
  have fit : x.toNat*y.toNat < 2^(bits+bits) := by
    rw [Nat.pow_add]; exact Nat.mul_lt_mul'' x.isLt y.isLt
  rw [Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt]
  exact Nat.div_lt_of_lt_mul (by rw [←Nat.pow_add]; exact fit)

private theorem countMagic (count : Word) :
    (mulResult (clipped count) 0x38e38e38e38e38f#64).2 = num (capacity count.toNat) := by
  have l : min count.toNat 4096 ≤ 4096 := Nat.min_le_right _ _
  have bound : capacity count.toNat ≤ 16384 := by unfold capacity; omega
  apply BitVec.eq_of_toNat_eq
  rw [highProductNat,clipNat,num_small bound,show (0x38e38e38e38e38f#64).toNat = 0x38e38e38e38e38f from rfl]
  exact divideRecords _ l

private theorem fdCore {bp : Word} {v : BitVec 16} (pc : s.pc = 0x2020f9) (w : Window s.ram sp)
    (arg : s.g 1 = fdWide v) (dest : s.g 2 = bp+0xffffffffffffffd0)
    (base : bp = sp-8) (loaded : v.toNat = file.val+1) :
    ∃ t, Steps (StackPart sp) s t ∧ t.pc = 0x202118 ∧ t.g 0 = 0 ∧ t.g 4 = s.g 4 ∧
      t.g 3 = s.g 3 ∧ t.g 15 = s.g 15 ∧
      t.ram = memStore s.ram (bp+0xffffffffffffffd0+0) (fdFile v) := by
  have test := (fdValue loaded).1
  have x10 := Steps.refl (StackPart sp) s
  have x11 := x10.next i2020f9 pc trivial
  have x12 := x11.next i2020ff rfl trivial
  have x13 := x12.next i202103 rfl rfl
  have x14 := x13.next i202105 (by
    simp only [i202103,i2020ff,i2020f9,View.go,View.set,View.signal,put,ite_true]
    rw [arg,test]; rfl) trivial
  have x15 := x14.next i202107 rfl trivial
  have x16 := x15.next i20210b rfl trivial
  have x17 := x16.next i202113 rfl (by
    simp only [i202113,i20210b,i202107,i202105,i202103,i2020ff,i2020f9,View.set,View.go,
      View.signal,put,show (2 : Gpr) ≠ 0 by decide,show (2 : Gpr) ≠ 1 by decide,
      show (2 : Gpr) ≠ 6 by decide,↓reduceIte]
    rw [addZero (s.g 2),dest]
    have store := frameWrite (s := s) (n := 8) (y := 0xffffffffffffffd0) w base 48
      (by decide) (by decide) (by decide) rfl
    exact ⟨store.backed,store.hi,store.mask⟩)
  have x18 := x17.next i202116 rfl trivial
  refine ⟨_,x18,rfl,?_,rfl,rfl,rfl,?_⟩
  · exact (show ∀ x : Word, ((x.setWidth 32 ^^^ x.setWidth 32).setWidth 64) = 0 by intro; simp) _
  · simp only [i202116,i202113,i20210b,i202107,i202105,i202103,i2020ff,i2020f9,
      View.write,View.set,View.go,View.signal,put,show (2 : Gpr) ≠ 0 by decide,
      show (2 : Gpr) ≠ 1 by decide,show (2 : Gpr) ≠ 6 by decide,
      show (1 : Gpr) ≠ 6 by decide,↓reduceIte]
    rw [arg,dest]
    rfl

private theorem fdCall (pc : s.pc = 0x2043d1) (w : Window s.ram sp) (data : Data s.ram)
    (ptr : s.g 4 = sp-num 96+8) (bp : s.g 5 = sp-8) (proc : s.g 7 = Roles.procAddr who)
    (arg : s.g 6 = num fd.val) (val : fdOfile s.ram who fd = file.val+1) :
    ∃ t, Steps (StackPart sp) s t ∧ t.pc = 0x2043e1 ∧ t.g 0 = 0 ∧
      t.g 4 = s.g 4 ∧ t.g 5 = s.g 5 ∧ t.g 3 = s.g 7 ∧ t.g 15 = s.g 15 ∧
      memLoad t.ram (s.g 5+0xffffffffffffffc0) 64 = s.g 2 ∧
      memLoad t.ram (s.g 5+0xffffffffffffffd0) 64 = ofileAddr file := by
  let b := s.g 5+0xffffffffffffffc0
  let a := s.g 5+0xffffffffffffffd0
  let u := s.g 4
  let z := memStore s.ram b (s.g 2)
  let st := pushPair z u (s.g 5) 0x2043e1
  let v := memLoad st (s.g 7+(s.g 6 <<< 2)+0x308) 16
  have lo := w.lo
  have hi := w.hi
  have ab : b.toNat = sp.toNat-72 := slotNat w bp 64 (by decide) (by decide)
  have aa : a.toNat = sp.toNat-56 := slotNat w bp 48 (by decide) (by decide)
  have uu : u.toNat = sp.toNat-88 := by
    have h : (sp-num 96).toNat = sp.toNat-96 := by
      rw [sub_word_toNat (by change 96 ≤ sp.toNat; omega)]; rfl
    unfold u
    rw [ptr,show (sp-num 96+8).toNat = (sp-num 96).toNat+8 from displaced _ 8 (by omega)]
    omega
  have e := sub8_toNat (a := u) (by omega)
  have g := sub8_toNat (a := u-8) (by omega)
  have eq : s.g 7+(s.g 6 <<< 2)+0x308 = fdAddr who fd := by rw [proc,arg,addrFd]
  have fdB := fdAddr_bounds who fd
  have stW : Window st sp := storeWindow (storeWindow (storeWindow w))
  have stD : Data st := data.store.store.store
  have loaded : v.toNat = file.val+1 := by
    unfold v st pushPair z
    rw [eq,apart _ (by omega) (by omega) (by omega),apart _ (by omega) (by omega) (by omega),
      apart _ (by omega) (by omega) (by omega)]
    exact val
  have result := (fdValue loaded).2
  have x0 := Steps.refl (StackPart sp) s
  have x1 := x0.next i2043d1 pc (frameWrite w bp 64 (by decide) (by decide) (by decide) rfl)
  have x2 := x1.next i2043d5 rfl trivial
  have x3 := x2.next i2043d9 rfl trivial
  have x4 := x3.next i2043dc rfl (by
    change StackSlot _ _
    refine ⟨(show Cell z (u-8) from (storeWindow w).cell (by omega) (by omega)),?_⟩
    intro j hj
    have := Pipes.small_add (a := u-8) (i := j) (by omega)
    change locked _ (u-8+BitVec.ofNat 64 j)
    refine ⟨⟨by omega,by omega⟩,fun bad => ?_⟩
    have : 0x1a00000 ≤ (u-8+BitVec.ofNat 64 j).toNat := bad.1
    omega)
  have x5 := x4.next i2020e0 rfl (by
    refine ⟨(show Cell (memStore z (u-8) (0x2043e1 : Word)) (u-8-8) from
      (storeWindow (storeWindow w)).cell (by omega) (by omega)),?_⟩
    intro j hj
    have := Pipes.small_add (a := u-8-8) (i := j) (by omega)
    change locked _ (u-8-8+BitVec.ofNat 64 j)
    refine ⟨⟨by omega,by omega⟩,fun bad => ?_⟩
    have : 0x1a00000 ≤ (u-8-8+BitVec.ofNat 64 j).toNat := bad.1
    omega)
  have x6 := x5.next i2020e1 rfl trivial
  have x7 := x6.next i2020e4 rfl trivial
  have x8 := x7.next i2020eb rfl trivial
  have x9 := x8.next i2020ef rfl rfl
  have x10 := x9.next i2020f1 (by
    change (if condHolds 7 (cmpSpec (s.g 6) 0x1f#64) then 0x202118#64 else 0x2020f1) = _
    rw [arg,fdNum]; rfl) (by
      change Readable _ (s.g 7+(s.g 6 <<< 2)+0x308) 2
      rw [eq]
      exact stD.rd rfl (by omega) (by omega))
  obtain ⟨t,z1,pc',ax,sp',r3,r15,mem⟩ := fdCore (s := i2020f1.step (i2020ef.step (i2020eb.step
    (i2020e4.step (i2020e1.step (i2020e0.step (i2043dc.step (i2043d9.step (i2043d5.step (i2043d1.step s))))))))))
    rfl stW rfl rfl bp loaded
  let post := memStore st (a+0) (fdFile v)
  have wp : Window post sp := storeWindow stW
  have restore : memLoad post (u-8-8) 64 = s.g 5 := by
    unfold post
    rw [addZero,apart _ (by omega) (by omega) (by omega)]
    exact memLoad_memStore _ _ (by decide) (by decide) _
  have address : memLoad post (u-8-8+8) 64 = 0x2043e1 := by
    unfold post st pushPair
    rw [BitVec.sub_add_cancel,addZero,apart _ (by omega) (by omega) (by omega),
        apart _ (by omega) (by omega) (by omega)]
    exact memLoad_memStore _ _ (by decide) (by decide) _
  have saved : memLoad post b 64 = s.g 2 := by
    unfold post st pushPair
    rw [addZero,apart _ (by omega) (by omega) (by omega),apart _ (by omega) (by omega) (by omega),
      apart _ (by omega) (by omega) (by omega)]
    exact memLoad_memStore _ _ (by decide) (by decide) _
  have found : memLoad post a 64 = ofileAddr file := by
    unfold post
    rw [addZero,result]
    exact memLoad_memStore _ _ (by decide) (by decide) _
  have mem' : t.ram = post := mem
  have loc : t.g 4 = u-8-8 := sp'
  have r : memLoad t.ram (t.g 4+8) 64 = 0x2043e1 := by rw [mem',loc,address]
  have x19 := (x10.trans z1).next i202118 pc' (by
    change Cell t.ram (t.g 4); rw [mem',loc]; exact wp.cell (by omega) (by omega))
  have x20 := x19.next i202119 rfl
    ⟨show Cell t.ram (t.g 4+8) by rw [mem',loc,BitVec.sub_add_cancel]; exact wp.cell (by omega) (by omega),
      show (memLoad t.ram (t.g 4+8) 64).toNat < 2^32 by rw [r]; decide⟩
  refine ⟨_,x20,r,ax,?_,?_,r3,r15,?_,?_⟩
  · change t.g 4+8+8 = u
    rw [loc,BitVec.sub_add_cancel,BitVec.sub_add_cancel]
  · change memLoad t.ram (t.g 4) 64 = _
    rw [mem',loc,restore]
  · change memLoad t.ram b 64 = _
    rw [mem',saved]
  · change memLoad t.ram a 64 = _
    rw [mem',found]

private structure DentSaved (m : Ram) (bp : Word) (who : Fin 16) (buf : Word) (file : Fin 128) : Prop where
  user : memLoad m (bp+0xffffffffffffffc0) 64 = buf
  proc : memLoad m (bp+0xffffffffffffffc8) 64 = Roles.procAddr who
  which : memLoad m (bp+0xffffffffffffffd0) 64 = ofileAddr file

private theorem dentSlots (pc : s.pc = 0x2043e1) (w : Window s.ram sp) (data : Data s.ram)
    (bp : s.g 5 = sp-8) (proc : s.g 3 = Roles.procAddr who) (cnt : s.g 15 = count)
    (zero : s.g 0 = 0) (out : memLoad s.ram (s.g 5+0xffffffffffffffc0) 64 = buf)
    (found : memLoad s.ram (s.g 5+0xffffffffffffffd0) 64 = ofileAddr file)
    (same : SameTables m s.ram) (kind : ofileKind m file = 2) (room : 72 ≤ count.toNat) :
    ∃ t, Steps (StackPart sp) s t ∧ t.pc = 0x204461 ∧ t.g 4 = s.g 4 ∧ t.g 5 = s.g 5 ∧
      t.g 7 = num 0 ∧ (t.g 14).setWidth 32 = ofileIdx m file ∧ t.g 12 = fileOffset m file ∧
      memLoad t.ram (s.g 5+0xffffffffffffffb8) 64 = num (capacity count.toNat) ∧
      DentSaved t.ram (s.g 5) who buf file := by
  let f := memLoad s.ram (s.g 5+0xffffffffffffffd0) 64
  let c := s.g 5+0xffffffffffffffb8
  let p := s.g 5+0xffffffffffffffc8
  let lim := (mulResult (clipped (s.g 15)) 0x38e38e38e38e38f#64).2
  let post := memStore (memStore s.ram p (s.g 3)) c lim
  have st : Data post := data.store.store
  have lo := w.lo
  have hi := w.hi
  have off := slotNat w bp 48 (by decide) (y := 0xffffffffffffffd0) (by decide)
  have user := slotNat w bp 64 (by decide) (y := 0xffffffffffffffc0) (by decide)
  have ps : p.toNat = sp.toNat-64 := slotNat w bp 56 (by decide) (by decide)
  have cs : c.toNat = sp.toNat-80 := slotNat w bp 72 (by decide) (by decide)
  have bd := ofileAddr_bounds file
  have fval : f = ofileAddr file := found
  have l4 : (f+4).toNat = (ofileAddr file).toNat+4 := by rw [fval]; exact displaced _ 4 (by omega)
  have l8 : (f+8).toNat = (ofileAddr file).toNat+8 := by rw [fval]; exact displaced _ 8 (by omega)
  have l16 : (f+16).toNat = (ofileAddr file).toNat+16 := by rw [fval]; exact displaced _ 16 (by omega)
  have ty : memLoad s.ram (f+4) 32 = 2 := by
    rw [same.get _ _ (by omega) (by omega),fval]; exact kind
  have x0 := Steps.refl (StackPart sp) s
  have x1 := x0.next i2043e1 pc trivial
  have x2 := x1.next i2043e4 rfl rfl
  have x3 := x2.next i2043ea (by
    change (if !((s.g 0 &&& s.g 0) == 0) then 0x2045d4#64 else 0x2043ea) = _
    rw [zero]; rfl) (areaRead (frameArea w bp 48 (by decide) (by decide) (by decide)) rfl)
  have x4 := x3.next i2043ee rfl trivial
  have x5 := x4.next i2043f5 rfl (show Readable _ (f+4) 4 from data.rd rfl (by omega) (by omega))
  have x6 := x5.next i2043f9 rfl rfl
  have x7 := x6.next i2043ff (by
    change (if !condHolds 4 (cmpSpec (memLoad s.ram (f+4) 32) 0x2#32) then
      0x2045d4#64 else 0x2043ff) = _
    rw [ty]; rfl) trivial
  have x8 := x7.next i204406 rfl trivial
  have x9 := x8.next i20440a rfl rfl
  have x10 := x9.next i204410 (by
    change (if condHolds 2 (cmpSpec (s.g 15) 0x48#64) then 0x2045d4#64 else 0x204410) = _
    rw [cnt,condHolds_2,Refine.cmpSpec_CF,show (0x48#64).toNat = 72 from rfl,decide_eq_false (Nat.not_lt.mpr room)]; rfl)
    (frameWrite w bp 56 (by decide) (by decide) (by decide) rfl)
  have x11 := x10.next i204414 rfl trivial
  have x12 := x11.next i20441b rfl trivial
  have x13 := x12.next i204420 rfl rfl
  have x14 := x13.next i204424 rfl trivial
  have x15 := x14.next i20442e rfl trivial
  have x16 := x15.next i204431 rfl (frameWrite (storeWindow w) bp 72 (by decide) (by decide) (by decide) rfl)
  have x17 := x16.next i204435 rfl (show Readable _ (f+8) 4 from st.rd rfl (by omega) (by omega))
  have x18 := x17.next i204439 rfl (show Readable _ (f+16) 8 from st.rd rfl (by omega) (by omega))
  have x19 := x18.next i20443d rfl trivial
  have x20 := x19.next i20443f rfl trivial
  refine ⟨_,x20,rfl,rfl,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · change (((s.g 7).setWidth 32 ^^^ (s.g 7).setWidth 32).setWidth 64) = num 0
    simp [num]
  · change ((memLoad post (f+8) 32).setWidth 64).setWidth 32 = _
    unfold post
    rw [BitVec.setWidth_setWidth (by decide),BitVec.setWidth_eq,
      apart _ (by omega) (by omega) (by omega),apart _ (by omega) (by omega) (by omega),
      same.get _ _ (by omega) (by omega),fval]; rfl
  · change memLoad post (f+16) 64 = _
    unfold post
    rw [apart _ (by omega) (by omega) (by omega),apart _ (by omega) (by omega) (by omega),
      same.get _ _ (by omega) (by omega),fval]; rfl
  · change memLoad post c 64 = _
    exact (memLoad_memStore _ _ (by decide) (by decide) lim).trans (by unfold lim; rw [cnt,countMagic])
  · change memLoad post (s.g 5+0xffffffffffffffc0) 64 = _
    unfold post
    rw [apart _ (by omega) (by omega) (by omega),apart _ (by omega) (by omega) (by omega),out]
  · change memLoad post p 64 = _
    unfold post
    rw [apart _ (by omega) (by omega) (by omega)]
    exact (memLoad_memStore _ _ (by decide) (by decide) _).trans proc
  · change memLoad post (s.g 5+0xffffffffffffffd0) 64 = _
    unfold post
    rw [apart _ (by omega) (by omega) (by omega),apart _ (by omega) (by omega) (by omega),found]

end End
end RamfsPath
namespace Transfer
open Startup Startup.Window Pipes
open JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart atOffset)
variable {r : KernelRun} {k l n i : Nat} {p q sp ret root w a : Word}
variable {buf : Word} {who : Fin 16}
private theorem emptyPageTransfer (o : Ordinary r)
    (a : AtCall r k root 0x205b90 ret sp (Roles.procAddr who) buf 0x629980 (num 0))
    (low : ret.toNat < 2^32) (room : Space (r.state k).cpu.external sp 11) :
    ∃ l, Pipes.Back r k l root ret sp ∧ reg (stage r l) 0 = 0 ∧ Flow r k l (StackPart sp) := by
  exact ⟨k+32, Transfer.emptyProcedure (d := true) (hub := 0x629980) (buf := buf) o a low room⟩

end Transfer
namespace RamfsPath
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open Channel Code
namespace End
open Spec Startup Startup.Window Transfer
open _root_.JobChannel.Harness (chunkMax)
variable {r : KernelRun} {k l : Nat} {root ret sp p q a : Word} {P : Word → Prop}
variable {s t : View} {m m' : Ram} {i n j : Nat} {x y buf hub : Word}
variable {xs ys : Spec.Bytes} {src dst : Word} {who : Fin 16} {ok : Bool}
variable {file : Fin 128} {fd : Fin 32} {count : Word} {is : List Nat}

private theorem SameTables.packed {d : Dword} {off last : Word}
    (same : SameTables m m') (scan : Enumeration m d off n is last) :
    pack m' is = pack m is := by
  induction scan with
  | full => rfl
  | eof => rfl
  | @more off last n i is good _ ih =>
    have lt : i < 256 := good.2.1
    have := baseNat lt
    have id : ino m' i = ino m i := same.get _ _ (by omega) (by omega)
    have mo : mode m' i = mode m i := same.node lt 16 32 (by decide)
    have pos : (name i).toNat = (base i).toNat + 40 := displaced _ 40 (by omega)
    have nm : readBytes m' (name i) 60 = readBytes m (name i) 60 := by
      apply List.map_congr_left
      intro j h
      have := List.mem_range.mp h
      have := displaced (name i) j (by omega)
      exact same.get _ _ (by omega) (by omega)
    change record m' i ++ pack m' is = record m i ++ pack m is
    rw [ih,record,record,nodeName,nodeName,id,mo,nm]

private theorem DentSaved.page (w : Window (r.state k).cpu.external sp)
    (s : DentSaved (r.state k).cpu.external (sp-8) who buf file)
    (fl : Flow r k l (PageWrites sp j)) :
    DentSaved (r.state l).cpu.external (sp-8) who buf file := by
  have := w.lo
  have := w.hi
  have := slotNat w rfl 64 (by decide) (y := 0xffffffffffffffc0) (by decide)
  have := slotNat w rfl 56 (by decide) (y := 0xffffffffffffffc8) (by decide)
  have := slotNat w rfl 48 (by decide) (y := 0xffffffffffffffd0) (by decide)
  exact ⟨(pageWord fl (by omega) (by omega) w).trans s.user,
    (pageWord fl (by omega) (by omega) w).trans s.proc,
    (pageWord fl (by omega) (by omega) w).trans s.which⟩

private theorem dentSetup (o : Ordinary r) (h : Reached r k root 0x2043d1)
    (map : Direct.Mapped r k root) (w : Window (r.state k).cpu.external sp)
    (data : Data (r.state k).cpu.external) (ptr : reg (stage r k) 4 = sp-num 96+8)
    (bp : reg (stage r k) 5 = sp-8) (proc : reg (stage r k) 7 = Roles.procAddr who)
    (arg : reg (stage r k) 6 = num fd.val) (out : reg (stage r k) 2 = buf)
    (cnt : reg (stage r k) 15 = count) (same : SameTables m (r.state k).cpu.external)
    (val : fdOfile m who fd = file.val+1) (kind : ofileKind m file = 2) (room : 72 ≤ count.toNat) :
    ∃ l, Reached r l root 0x204461 ∧ reg (stage r l) 4 = sp-num 96+8 ∧
      reg (stage r l) 5 = sp-8 ∧ reg (stage r l) 7 = num 0 ∧
      (reg (stage r l) 14).setWidth 32 = ofileIdx m file ∧ reg (stage r l) 12 = fileOffset m file ∧
      memLoad (r.state l).cpu.external (reg (stage r l) 5+0xffffffffffffffb8) 64 =
        num (0+capacity count.toNat) ∧ DentSaved (r.state l).cpu.external (sp-8) who buf file ∧
      Flow r k l (StackPart sp) := by
  let s := Code.initial r k 0x2043d1
  have real : Realized s := ⟨_,_,_,o,h,map,beginView⟩
  have v : fdOfile (r.state k).cpu.external who fd = file.val+1 := by
    have := fdAddr_bounds who fd
    unfold fdOfile
    rw [same.get _ _ (by omega) (by omega)]
    exact val
  obtain ⟨t,first,atRet,ax,rsp,base,c,amt,b,f⟩ :=
    fdCall (s := s) rfl w data ptr bp proc arg v
  have ef := effect real first
  have same' := ef.tables same (by intro x a; exact Nat.le_trans (by decide) a.1)
  have tp := base.trans bp
  rw [←base] at b f
  obtain ⟨u,rest,atEnd,r4,r5,r7,r14,r12,limit,saved⟩ :=
    dentSlots atRet (ef.window w) (ef.data data) tp (c.trans proc) (amt.trans cnt) ax (b.trans out) f
      same' kind room
  obtain ⟨l,z⟩ := (first.trans rest).run o h map beginView
  have eq := (z.model.regs 5).trans (r5.trans tp)
  have := w.lo
  have := w.hi
  have := slotNat w tp 72 (by decide) (y := 0xffffffffffffffb8) (by decide)
  have := slotNat w tp 64 (by decide) (y := 0xffffffffffffffc0) (by decide)
  have := slotNat w tp 56 (by decide) (y := 0xffffffffffffffc8) (by decide)
  have := slotNat w tp 48 (by decide) (y := 0xffffffffffffffd0) (by decide)
  refine ⟨_,z.dest atEnd,(z.model.regs 4).trans (r4.trans (rsp.trans ptr)),eq,(z.model.regs 7).trans r7,
    (congrArg (BitVec.setWidth 32) (z.model.regs 14)).trans r14,(z.model.regs 12).trans r12,?_,?_,z.flow⟩
  · rw [eq,←tp,mirrorWord z.model _ _ (by omega),limit,Nat.zero_add]
  rw [←tp]
  exact ⟨(mirrorWord z.model _ _ (by omega)).trans saved.user,
    (mirrorWord z.model _ _ (by omega)).trans saved.proc,
    (mirrorWord z.model _ _ (by omega)).trans saved.which⟩

private def DentWork (sp x : Word) :=
  StackPart sp x ∨ (0x629980 ≤ x.toNat ∧ x.toNat < 0x62a980)

private theorem workPage (sp x : Word) (h : PageWrites sp 0 x) : DentWork sp x := by
  unfold PageWrites at h
  unfold DentWork StackPart
  omega

private theorem workBd (w : Window m sp) (x : Word) (h : DentWork sp x) :
    0x20d210 ≤ x.toNat ∧ x.toNat < 0x1600000 := by
  have := w.hi
  unfold DentWork StackPart at h
  omega

private theorem workMap (w : Window (r.state k).cpu.external sp) (map : Direct.Mapped r k root)
    (fl : Flow r k l (DentWork sp)) : Direct.Mapped r l root := by
  apply fl.mapped map
  intro x t hit
  have : 0x1a00000 ≤ x.toNat := t.1
  have := workBd w x hit
  omega

private theorem workTop (w : Window (r.state k).cpu.external sp)
    (cell : Contains (r.state k).cpu.external sp ret) (fl : Flow r k l (DentWork sp)) :
    Contains (r.state l).cpu.external sp ret := by
  have := w.lo
  exact cell.above (Nat.le_refl _) (fun x l h => fl.frame _ (.inl h)
    (by unfold DentWork StackPart; omega))

private theorem dentPrepare (o : Ordinary r) (h : Reached r k root 0x20459d)
    (map : Direct.Mapped r k root) (w : Window (r.state k).cpu.external sp)
    (ptr : reg (stage r k) 4 = sp-num 96+8) (bp : reg (stage r k) 5 = sp-8)
    (len : reg (stage r k) 7 = num n) (saved : DentSaved (r.state k).cpu.external (sp-8) who buf file) :
    ∃ l, AtCall r l root 0x205b90 0x2045ba (sp-num 96) (Roles.procAddr who) buf 0x629980 (num (72*n)) ∧
      reg (stage r l) 5 = sp-8 ∧ reg (stage r l) 12 = reg (stage r k) 12 ∧
      reg (stage r l) 15 = num (72*n) ∧
      memLoad (r.state l).cpu.external (savedOfile r l) 64 = ofileAddr file ∧
      Flow r k l (StackPart sp) := by
  have lo := w.lo
  have hi := w.hi
  have loc : (sp-num 96).toNat = sp.toNat-96 := by
    rw [sub_word_toNat (by change 96 ≤ sp.toNat; omega)]; rfl
  have a := beginSegment (fun _ => False) h map
  have b := a.next o i20459d rfl trivial
  have c := b.next o i2045a1 rfl trivial
  have d := c.next o i2045a5 rfl trivial
  have e := d.next o i2045aa rfl (areaRead (frameArea w bp 56 (by decide) (by decide) (by decide)) rfl)
  have f := e.next o i2045ae rfl (areaRead (frameArea w bp 64 (by decide) (by decide) (by decide)) rfl)
  have z := f.next o i2045b2 rfl trivial
  have cnt : reg (stage r (k+6)) 15 = num (72*n) := by
    rw [z.model.regs]
    change (reg (stage r k) 7 <<< 3) + ((reg (stage r k) 7 <<< 3) <<< 3) + 0 = _
    rw [len]
    exact (addZero _).trans (recOff n)
  have proc : reg (stage r (k+6)) 7 = Roles.procAddr who := by
    rw [z.model.regs]
    change memLoad (r.state k).cpu.external (reg (stage r k) 5+0xffffffffffffffc8) 64 = _
    rw [bp,saved.proc]
  have user : reg (stage r (k+6)) 6 = buf := by
    rw [z.model.regs]
    change memLoad (r.state k).cpu.external (reg (stage r k) 5+0xffffffffffffffc0) 64 = _
    rw [bp,saved.user]
  have push : Pushed r (k+6) root 0x205b90 (sp-num 96) 0x2045ba :=
    call o (show Reached r (k+6) root 0x2045b5 from z.reach) (by rw [z.model.regs]; change reg (stage r k) 4 - 8 = _; rw [ptr,BitVec.add_sub_cancel])
      ((w.move z.flow).cell (by omega) (by omega)) 0x15d6 b2045b5 (by decide)
  have fl := Flow.push (z := sp) push (by omega)
  have all := (z.flow.allow (fun _ h => False.elim h)).trans fl
  have base := (push.regs 5 (by decide)).trans ((z.model.regs 5).trans bp)
  refine ⟨_,⟨push.dest,push.ptr,all.cell (w.cell (by omega) (by omega)),push.top,
    (push.regs 7 (by decide)).trans proc,(push.regs 6 (by decide)).trans user,
    (push.regs 2 (by decide)).trans (z.model.regs 2),
    (push.regs 1 (by decide)).trans ((z.model.regs 1).trans ((z.model.regs 15).symm.trans cnt))⟩,
    base,(push.regs 12 (by decide)).trans (z.model.regs 12),(push.regs 15 (by decide)).trans cnt,?_,all⟩
  unfold savedOfile
  rw [base]
  have := slotNat w rfl 48 (by decide) (y := 0xffffffffffffffd0) (by decide)
  apply Eq.trans _ saved.which
  apply memLoad_eq_of_bytes
  intro i lt
  have e := Pipes.small_add (a := sp-8+0xffffffffffffffd0) (i := i) (by omega)
  rw [push.store _ (by omega),memStore_getElem?_of_ne _ _ _ _ (by
    intro j hj eq
    have := Pipes.small_add (a := sp-num 96) (i := j) (by omega)
    rw [eq] at this; omega)]
  exact z.flow.frame _ (.inl (by omega)) (fun h => h)

private theorem dentFault (o : Ordinary r)
    (a : AtCall r k root 0x205b90 0x2045ba (sp-num 96) (Roles.procAddr who) buf 0x629980 (num n))
    (map : Direct.Mapped r k root) (w : Window (r.state k).cpu.external sp)
    (cell : Contains (r.state k).cpu.external sp ret) (low : ret.toNat < 2^32)
    (pos : 0 < n) (cap : n ≤ chunkMax)
    (bad : InvalidUserSpan (r.state k).cpu.external who buf n true) :
    ∃ l, Reached r l root ret ∧ reg (stage r l) 4 = sp+8 ∧ reg (stage r l) 0 = eft ∧
      Flow r k l (StackPart sp) := by
  have := w.lo
  have := w.hi
  have loc : (sp-num 96).toNat = sp.toNat-96 := by
    rw [sub_word_toNat (by change 96 ≤ sp.toNat; omega)]; rfl
  obtain ⟨back,rv,fl⟩ := copyToUserFault o a (by decide) (w.space (by omega) (by omega)) pos cap bad
  let j := k + copyFaultCost (r.state k).cpu.external who buf n true
  have wide : Flow r k j (StackPart sp) := fl.allow (fun _ h => ⟨h.1,by have := h.2; omega⟩)
  have mp := callerMap w map (wide.allow (fun _ h => .inl h))
  have b := beginSegment (fun _ => False) back.dest mp
  have c := b.next o i2045ba rfl trivial
  have d := c.next o i2045bd rfl trivial
  have e := d.next o i2045c4 rfl trivial
  have f := e.next o i2045c7 rfl rfl
  have reach : Reached r (j+4) root 0x2045d4 := f.dest (by
    change (if !((reg (stage r j) 0 &&& reg (stage r j) 0) == 0) then 0x2045d4#64 else 0x2045c9) = _
    rw [rv]; rfl)
  have all := wide.trans (f.flow.allow (fun _ h => False.elim h))
  obtain ⟨l,pc,ptr,ans,g⟩ := dentLeave o reach f.map (w.move all)
    ((f.model.regs 4).trans back.ptr)
    (callerCell w cell (all.allow (fun _ h => .inl h))).value low
  exact ⟨l,pc,ptr,ans.trans (f.model.regs 0),all.trans (g.allow (fun _ h => False.elim h))⟩

private theorem dentEmpty (o : Ordinary r)
    (a : AtCall r k root 0x205b90 0x2045ba (sp-num 96) (Roles.procAddr who) buf 0x629980 (num 0))
    (map : Direct.Mapped r k root) (w : Window (r.state k).cpu.external sp)
    (cell : Contains (r.state k).cpu.external sp ret) (low : ret.toNat < 2^32)
    (data : Data (r.state k).cpu.external) (bp : reg (stage r k) 5 = sp-8)
    (len : reg (stage r k) 15 = num 0)
    (which : memLoad (r.state k).cpu.external (savedOfile r k) 64 = ofileAddr file) :
    ∃ l, Reached r l root ret ∧ reg (stage r l) 4 = sp+8 ∧ reg (stage r l) 0 = num 0 ∧
      fileOffset (r.state l).cpu.external file = reg (stage r k) 12 ∧
      Flow r k l (Mask sp (fun _ => False) (.offset file)) := by
  have := w.lo
  have := w.hi
  have loc : (sp-num 96).toNat = sp.toNat-96 := by
    rw [sub_word_toNat (by change 96 ≤ sp.toNat; omega)]; rfl
  obtain ⟨j,back,rv,fl⟩ := emptyPageTransfer o a (by decide) (w.space (by omega) (by omega))
  have wide : Flow r k j (StackPart sp) := fl.allow (fun _ h => ⟨h.1,by have := h.2; omega⟩)
  have mp := callerMap w map (wide.allow (fun _ h => .inl h))
  have base := (back.keep 5 (by decide) (by decide)).trans bp
  have slot : LowArea (r.state j).cpu.external (savedOfile r j) 8 :=
    frameArea (w.move fl) base 48 (by decide) (by decide) (by decide)
  have addr : savedOfile r j = savedOfile r k := congrArg (· + 0xffffffffffffffd0)
    (back.keep 5 (by decide) (by decide))
  have saved : memLoad (r.state j).cpu.external (savedOfile r j) 64 = ofileAddr file := by
    have pos : (savedOfile r k).toNat = sp.toNat-56 := slotNat w bp 48 (by decide) (by decide)
    rw [addr]
    refine (flowMemLoadEq fl _ 64 (by omega) ?_).trans which
    intro i lt hit
    have := Pipes.small_add (a := savedOfile r k) (i := i) (by omega)
    have := hit.2; omega
  have := ofileAddr_bounds file
  have off : (ofileAddr file + 16).toNat = (ofileAddr file).toNat + 16 := displaced _ 16 (by omega)
  obtain ⟨l,pc,ptr,ans,cursor,tail⟩ := dentCommit o back.dest mp file slot saved
    (Live.area (data.move fl) (by decide) (by decide) (by omega) (by omega)) (w.move fl) back.ptr
    (callerCell w cell (wide.allow (fun _ h => .inl h))).value low rv
  exact ⟨l,pc,ptr,ans.trans ((back.keep 15 (by decide) (by decide)).trans len),
    cursor.trans (back.keep 12 (by decide) (by decide)),
    (wide.allow (fun _ h => .inl h)).trans (tail.allow (fun _ h => .inr (.inr h)))⟩

def DentScratch (x : Word) := 0x629980 ≤ x.toNat ∧ x.toNat < 0x62a980

def DentReply (r : KernelRun) (k l : Nat) (root ret : Word) (who : Fin 16) (fd : Fin 32)
    (file : Fin 128) (buf count : Word) (ok : Bool) :=
  let m := (r.state k).cpu.external
  let top := reg (stage r k) 4
  let addr := userByte who buf
  let page := dentPage m file count.toNat
  let bs := pack m page.1
  let rv := (getdentsCall m who fd.val count.toNat addr ok).1
  (rv = eacces ∧ Complete r k l root ret rv .none (Mask top DentScratch .none)) ∨
    Enumeration m (ofileIdx m file) (fileOffset m file) (capacity count.toNat) page.1 page.2 ∧
      bs.length = 72 * page.1.length ∧ bs.length ≤ min count.toNat 4096 ∧
      ((ok = false ∧ 0 < bs.length ∧ rv = eft ∧
          Complete r k l root ret rv .none (Mask top DentScratch .none)) ∨
        ((ok = true ∨ bs = []) ∧ rv = num bs.length ∧
          Complete r k l root ret rv (.offset file)
            (Mask top (fun x => DentScratch x ∨ Direct.Seen addr bs.length x) (.offset file)) ∧
          ImageAt (r.state l).cpu.external addr bs ∧ fileOffset (r.state l).cpu.external file = page.2))

private theorem getdentsValue (enabled : hasFs m who) (val : fdOfile m who fd = file.val+1)
    (kind : ofileKind m file = 2) (room : 72 ≤ count.toNat) (ok : Bool) (buf : Word) :
    let bs := pack m (dentPage m file count.toNat).1
    (getdentsCall m who fd.val count.toNat (userByte who buf) ok).1 =
      if ok || bs.isEmpty then num bs.length else eft := by
  unfold getdentsCall
  rw [ite_eq_right enabled]
  split
  · dsimp only
    split
    · rename_i valid bound
      have e : (⟨fdOfile m who ⟨fd.val,valid⟩-1,by omega⟩ : Fin 128) = file :=
        Fin.ext (by change fdOfile m who fd - 1 = _; rw [val]; simp)
      rw [e,dentResult,ite_eq_right (fun bad : ofileKind m file ≠ 2 => bad kind),ite_eq_right (Nat.not_lt.mpr room)]
      dsimp only
      split <;> rfl
    rename_i denied
    exact False.elim (denied (by change 0 < fdOfile m who fd ∧ fdOfile m who fd ≤ 128; omega))
  omega

private theorem workMask (x : Word) (h : DentWork sp x) : Mask sp DentScratch .none x := by
  rcases h with h|h
  · exact .inl h
  exact .inr (.inl ⟨Nat.le_trans (by decide) h.1,h⟩)

private theorem dentSuccessMask (who : Fin 16) (buf : Word) (n : Nat) (file : Fin 128)
    (x : Word) (h : DentWork sp x) :
    Mask sp (fun y => DentScratch y ∨ Direct.Seen (userByte who buf) n y) (.offset file) x := by
  rcases h with h|h
  · exact .inl h
  exact .inr (.inl ⟨Nat.le_trans (by decide) h.1,.inl h⟩)

private theorem dentFinish (o : Ordinary r)
    (w : Window (r.state k).cpu.external (reg (stage r k) 4))
    (cell : Contains (r.state k).cpu.external (reg (stage r k) 4) ret) (low : ret.toNat < 2^32)
    (map : Direct.Mapped r k root) (data : Data (r.state k).cpu.external)
    (enabled : hasFs (r.state k).cpu.external who)
    (val : fdOfile (r.state k).cpu.external who fd = file.val+1)
    (kind : ofileKind (r.state k).cpu.external file = 2) (room : 72 ≤ count.toNat)
    (front : Flow r k l (DentWork (reg (stage r k) 4)))
    (call : AtCall r l root 0x205b90 0x2045ba (reg (stage r k) 4-num 96)
      (Roles.procAddr who) buf 0x629980 (num (72*(dentPage (r.state k).cpu.external file count.toNat).1.length)))
    (bp : reg (stage r l) 5 = reg (stage r k) 4-8)
    (len : reg (stage r l) 15 = num (72*(dentPage (r.state k).cpu.external file count.toNat).1.length))
    (which : memLoad (r.state l).cpu.external (savedOfile r l) 64 = ofileAddr file)
    (last : reg (stage r l) 12 = (dentPage (r.state k).cpu.external file count.toNat).2)
    (img : ImageAt (r.state l).cpu.external Pipes.scratch
      (pack (r.state k).cpu.external (dentPage (r.state k).cpu.external file count.toNat).1))
    (plan : ∀ n, n = (pack (r.state k).cpu.external
      (dentPage (r.state k).cpu.external file count.toNat).1).length →
      0 < n → CopyPlan (r.state k).cpu.external who buf n ok) :
    ∃ u, DentReply r k u root ret who fd file buf count ok := by
  let sp := reg (stage r k) 4
  let m := (r.state k).cpu.external
  let page := dentPage m file count.toNat
  let bs := pack m page.1
  let addr := userByte who buf
  let rv := (getdentsCall m who fd.val count.toNat addr ok).1
  have scan : Enumeration m (ofileIdx m file) (fileOffset m file) (capacity count.toNat) page.1 page.2 :=
    enumeration_complete _ _ _ _
  have size : bs.length = 72*page.1.length := pack_size _ _
  have bound := scan.bound
  have fit : bs.length ≤ min count.toNat 4096 := by unfold capacity at bound; omega
  have mx : bs.length ≤ chunkMax := by unfold chunkMax; omega
  have res : rv = if ok || bs.isEmpty then num bs.length else eft := getdentsValue enabled val kind room ok buf
  have mp := workMap w map front
  have top := workTop w cell front
  have now := w.move front
  have st := data.move front
  rw [←size] at call len
  by_cases z : bs.length = 0
  · have nil := List.eq_nil_of_length_eq_zero z
    have value : rv = num bs.length := by rw [res,nil]; cases ok <;> rfl
    rw [z] at call len
    obtain ⟨u,pc,rsp,v,off,fl⟩ := dentEmpty o call mp now top low st bp len which
    have all := (front.allow (dentSuccessMask who buf bs.length file)).trans (fl.allow (by
      rintro x (h|h|h)
      · exact .inl h
      · exact False.elim h.2
      exact .inr (.inr h)))
    refine ⟨u,.inr ⟨scan,size,fit,.inr ⟨.inr nil,value,⟨pc,rsp,?_,all,preserve all⟩,?_,off.trans last⟩⟩⟩
    · exact v.trans ((congrArg num z.symm).trans value.symm)
    · change ImageAt _ _ bs
      rw [nil]; exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  have pos : 0 < bs.length := by omega
  have pp := (plan bs.length rfl pos).move pos front (workBd w)
  cases ok with
  | false =>
    have value : rv = eft := by
      rw [res]
      have ne : bs.isEmpty = false := by
        cases e : bs with
        | nil => rw [e] at pos; contradiction
        | cons => rfl
      rw [ne]; rfl
    obtain ⟨u,pc,rsp,v,fl⟩ := dentFault o call mp now top low pos mx pp
    have all := (front.allow workMask).trans (fl.allow (fun _ h => .inl h))
    exact ⟨u,.inr ⟨scan,size,fit,.inl ⟨rfl,pos,value,
      ⟨pc,rsp,v.trans value.symm,all,preserve all⟩⟩⟩⟩
  | true =>
    have value : rv = num bs.length := res
    obtain ⟨live,words,sparse,span,resident⟩ := pp
    have same : SameTables m (r.state l).cpu.external := by
      intro x h
      have := h.2
      apply front.frame _ (.inl (by omega))
      unfold DentWork StackPart; omega
    have copied : pack (r.state l).cpu.external page.1 = bs := same.packed scan
    have packed : ImageAt (r.state l).cpu.external Pipes.scratch
        (pack (r.state l).cpu.external page.1) := by rw [copied]; exact img
    obtain ⟨u,pc,rsp,v,after,off,fl,_⟩ := getdents_copy_ret file o mp call now bp top low st
      which len size packed words sparse span pos mx resident
    rw [copied] at after
    have loc : (sp-num 96).toNat = sp.toNat-96 := by
      have lo : 0x1200000 + 280 ≤ sp.toNat := w.lo
      rw [sub_word_toNat (by change 96 ≤ sp.toNat; omega)]; rfl
    have all := (front.allow (dentSuccessMask who buf bs.length file)).trans (fl.allow (by
      rintro x (h|h|h)
      · have : x.toNat < (sp-num 96).toNat := h.2
        exact .inl ⟨h.1,show x.toNat < sp.toNat by omega⟩
      · exact .inr (.inl ⟨h.1,.inr h.2⟩)
      exact .inr (.inr h)))
    exact ⟨u,.inr ⟨scan,size,fit,.inr ⟨.inl rfl,value,⟨pc,rsp,v.trans value.symm,all,preserve all⟩,
      after,off.trans last⟩⟩⟩

theorem sys_getdents64_direct (o : Ordinary r) (h : Reached r k root 0x2043b0)
    (map : Direct.Mapped r k root) (w : Window (r.state k).cpu.external (reg (stage r k) 4))
    (cell : Contains (r.state k).cpu.external (reg (stage r k) 4) ret) (low : ret.toNat < 2^32)
    (data : Data (r.state k).cpu.external) (proc : reg (stage r k) 7 = Roles.procAddr who)
    (arg : reg (stage r k) 6 = num fd.val) (out : reg (stage r k) 2 = buf)
    (cnt : reg (stage r k) 1 = count) (val : fdOfile (r.state k).cpu.external who fd = file.val+1)
    (kind : ofileKind (r.state k).cpu.external file = 2) (room : 72 ≤ count.toNat)
    (plan : let n := (pack (r.state k).cpu.external
      (dentPage (r.state k).cpu.external file count.toNat).1).length
      0 < n → CopyPlan (r.state k).cpu.external who buf n ok) :
    ∃ l, DentReply r k l root ret who fd file buf count ok := by
  let m := (r.state k).cpu.external
  let sp := reg (stage r k) 4
  have rd : LowArea m (fsFlag r k) 4 := by
    unfold fsFlag; rw [proc]; exact procField data who (n := 0x2c4) (by decide)
  by_cases enabled : hasFs m who
  case neg =>
    have no : memLoad m (Roles.procAddr who+0x2c4) 32 = 0 := Classical.byContradiction enabled
    have z := sys_getdents64_denied o h rfl cell low rd.1 (by unfold fsFlag; rw [proc]; exact no)
    have fl : Flow r k (k+4) (Mask sp DentScratch .none) := z.result.flow.allow (fun _ bad => False.elim bad)
    refine ⟨k+4,.inl ?_⟩
    unfold getdentsCall
    rw [ite_eq_left no]
    exact ⟨rfl,z.result.dest,z.result.rsp,z.result.rax,fl,preserve fl⟩
  obtain ⟨a,dest,ptr,bp,r15,r7,r6,r2,start⟩ := dentStart o h map w rd (by
    unfold fsFlag; rw [proc]; exact enabled)
  have fs : Flow r k a (CallerWrites sp) := start.allow (fun _ h => .inl h)
  obtain ⟨b,pc,rsp,base,zero,di,off,cap,saved,run⟩ :=
    dentSetup o dest (callerMap w map fs) (w.move start) (data.move start) ptr bp
      (r7.trans proc) (r6.trans arg) (r2.trans out) (r15.trans cnt) (callerTables w fs) val kind room
  have all := start.trans run
  have pre : Flow r k b (CallerWrites sp) := all.allow (fun _ h => .inl h)
  have fit : 0 + capacity count.toNat ≤ 56 := by unfold capacity; omega
  obtain ⟨c,done,rsp',bp',len,last,img,fl⟩ := pageLoop o (ofileIdx m file) (capacity count.toNat)
    (fileOffset m file) pc (callerMap w map pre) (w.move all) (data.move all) (callerTables w pre)
    rsp base zero di off fit cap
  rw [Nat.zero_add] at len
  have before : Flow r k c (DentWork sp) :=
    (all.allow (fun _ h => .inl h)).trans (fl.allow (workPage sp))
  obtain ⟨d,call,bp'',r12,amt,which,after⟩ := dentPrepare o done (workMap w map before) (w.move before)
    rsp' bp' len (saved.page (w.move all) fl)
  have front := before.trans (after.allow (fun _ h => .inl h))
  have packed : ImageAt (r.state d).cpu.external Pipes.scratch (pack m (dentPage m file count.toNat).1) := by
    intro i lt
    have bound : (dentPage m file count.toNat).1.length ≤ capacity count.toNat :=
      (enumeration_complete _ _ _ _).bound
    rw [pack_size] at lt
    have sz : i < chunkMax := by unfold chunkMax; omega
    have pos := Pipes.scratchVal sz
    have eq : Pipes.scratch i = linear (recAddr 0) i := by
      unfold linear recAddr Pipes.scratch
      rw [show BitVec.ofNat 64 (72*0) = 0#64 by decide,BitVec.add_zero]; rfl
    refine Eq.trans (byteEq (after.frame _ (.inl (by omega)) (fun h => by have := h.1; omega))) ?_
    rw [eq]
    exact img i (by rw [pack_size]; exact lt)
  exact dentFinish o w cell low map data enabled val kind room front call bp'' amt which
    (r12.trans last) packed (by intro n e; subst n; exact plan)

end End
end RamfsPath
end JobChannel.HTTPS.Agent.Low
