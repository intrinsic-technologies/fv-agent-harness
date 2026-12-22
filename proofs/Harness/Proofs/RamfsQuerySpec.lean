import Harness.Proofs.RamfsQuery
import Harness.Proofs.CopyBridge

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
abbrev Byte := BitVec 8
abbrev Dword := BitVec 32
variable {s t u : View} {m m' : Ram} {i n : Nat} {x y : Word}

structure Steps (P : Word → Prop) (s t : View) : Prop where
  run : ∀ {r : KernelRun} {k : Nat} {root : Word}, Ordinary r → Reached r k root s.pc →
    Direct.Mapped r k root → Mirrors r k s → ∃ l, Segment r k l root P t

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

def Live (m : Ram) (lo hi : Nat) :=
  ∀ z : Word, lo ≤ z.toNat → z.toNat < hi → (m[z]?).isSome

def Data (m : Ram) := Live m 0x20d210 0x62a980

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

def atByte (m : Ram) (x : Word) (j : Nat) := memLoad m (x + num j) 8

def NameArea (x : Word) := 0x20d210 ≤ x.toNat ∧ x.toNat + 61 ≤ 0x62a980

structure Terminated (m : Ram) (y : Word) (n : Nat) : Prop where
  fit : n ≤ 60
  nz : ∀ j < n, atByte m y j ≠ 0
  nul : atByte m y n = 0

def Same (m : Ram) (x y : Word) (i n : Nat) : Prop :=
  ∀ j, i ≤ j → j ≤ n → atByte m x j = atByte m y j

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

structure Workspace (m : Ram) (sp : Word) : Prop where
  data : Data m
  low : 0x1200000 + 16 ≤ sp.toNat
  high : sp.toNat + 96 ≤ 0x1600000
  stack : Live m (sp.toNat - 16) (sp.toNat + 96)

private theorem Workspace.store {b : BitVec n} (h : Workspace m sp) :
    Workspace (memStore m x b) sp := ⟨h.data.store,h.low,h.high,h.stack.store⟩

def ScanWrites (sp : Word) (z : Word) :=
  (sp.toNat - 16 ≤ z.toNat ∧ z.toNat < sp.toNat) ∨
  (sp.toNat + 24 ≤ z.toNat ∧ z.toNat < sp.toNat + 32)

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

def callMem (m : Ram) (sp bp : Word) :=
  memStore (memStore m (sp-8) (0x204134#64)) (sp-8-8) bp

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

def base (i : Nat) : Word := num (0x222ae0 + i * 0x2068)
def name (i : Nat) : Word := base i + 40
def ino (m : Ram) (i : Nat) := memLoad m (base i) 64
def size (m : Ram) (i : Nat) := memLoad m (base i + 8) 64
def mode (m : Ram) (i : Nat) := memLoad m (base i + 16) 32
def owner (m : Ram) (i : Nat) := memLoad m (base i + 20) 32
def parent (m : Ram) (i : Nat) := memLoad m (base i + 24) 32
def links (m : Ram) (i : Nat) := memLoad m (base i + 28) 32

def Child (m : Ram) (dir : Dword) (i : Nat) : Prop :=
  ino m i ≠ 0 ∧ links m i ≠ 0 ∧ parent m i = dir

def Matches (m : Ram) (dir : Dword) (leaf : Word) (n i : Nat) :=
  Child m dir i ∧ Same m (name i) leaf 0 n

def First (test : Nat → Prop) (start : Nat) (v : Word) :=
  (v = 0xffffffff ∧ ∀ j, start ≤ j → j < 256 → ¬test j) ∨
  ∃ i, start ≤ i ∧ i < 256 ∧ v = num i ∧ test i ∧ ∀ j, start ≤ j → j < i → ¬test j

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

structure Scan where
  mem : Ram
  stack : Word
  dir : Dword
  leaf : Word
  len : Nat
  last : Byte
  buf : Word
  pos : Word
  dirOut : Word
  inoOut : Word

variable {c : Scan}

def Scan.matchAt (c : Scan) := Matches c.mem c.dir c.leaf c.len

structure Locals (c : Scan) (m : Ram) : Prop where
  room : Workspace m c.stack
  leafArea : NameArea c.leaf
  term : Terminated m c.leaf c.len
  check : ∀ i, i < 256 → (Matches m c.dir c.leaf c.len i ↔ c.matchAt i)
  rbx : memLoad m (c.stack + num 8) 64 = c.leaf
  r14 : memLoad m (c.stack + num 32) 64 = c.inoOut
  r15 : memLoad m (c.stack + num 40) 64 = c.dirOut
  r8 : memLoad m (c.stack + num 48) 32 = c.dir
  r11 : memLoad m (c.stack + num 55) 8 = c.last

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

structure ScanRegs (c : Scan) (s : View) (i : Nat) : Prop where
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

private theorem ScanRegs.keep (a : ScanRegs c s i) (h : t.ram = s.ram)
    (g : ∀ j, j ≠ 1 → j ≠ 2 → t.g j = s.g j) : ScanRegs c t i := by
  refine ⟨h.symm ▸ a.mem,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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

private theorem compareRestore (pc : s.pc = 0x204126) (a : ScanRegs c s i) (l : i < 256) :
    ∃ t, Steps (ScanWrites c.stack) s t ∧ ScanRegs c t i ∧ (t.g 2).setWidth 8 = 1 ∧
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
  have post : ScanRegs c t i := by
    refine ⟨saved,sp,frame,?_,?_,?_,buf.trans a.buf,pos.trans a.pos,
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

private theorem iteration (pc : s.pc = 0x204110) (a : ScanRegs c s i) (l : i < 256) :
    ∃ t, Steps (ScanWrites c.stack) s t ∧ ScanRegs c t i ∧ (t.g 2).setWidth 8 = 1 ∧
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

def Scan.resume (c : Scan) : Word := if c.last = 0 then 0x2041a8 else 0x2041da

structure Found (c : Scan) (t : View) (v : Word) : Prop where
  pc : t.pc = c.resume
  index : t.g 1 = v
  sp : t.g 4 = c.stack
  bp : t.g 5 = c.stack + 96
  leaf : t.g 3 = c.leaf
  dir : (t.g 8).setWidth 32 = c.dir
  last : (t.g 11).setWidth 8 = c.last
  buf : t.g 12 = c.buf
  pos : t.g 13 = c.pos
  destIno : t.g 14 = c.inoOut
  destDir : t.g 15 = c.dirOut
  tagged : (t.g 2).setWidth 8 = 1

private theorem lastPC (a : ScanRegs c s i) :
    (if (((s.g 11).setWidth 8 &&& (s.g 11).setWidth 8) == 0)
      then 0x2041a8#64 else 0x2041da) = c.resume := by
  rw [a.last]; simp [Scan.resume] <;> rfl

private theorem endMiss (pc : s.pc = 0x204196) (a : ScanRegs c s i)
    (tag : (s.g 2).setWidth 8 = 1) :
    ∃ t, Steps (ScanWrites c.stack) s t ∧ Found c t 0xffffffff := by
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
  refine ⟨_,g,last,rfl,a.sp,a.bp,a.leaf,a.dir,a.last,a.buf,a.pos,?_,?_,tag⟩
  · change memLoad s.ram (s.g 5 + 0xffffffffffffffc0) 64 = _
    rw [stackAt (d := 0xffffffffffffffc0) a.bp 32 rfl,a.mem.r14]
  · change memLoad s.ram (s.g 5 + 0xffffffffffffffc8) 64 = _
    rw [stackAt (d := 0xffffffffffffffc8) a.bp 40 rfl,a.mem.r15]

private theorem endHit (pc : s.pc = 0x204152) (a : ScanRegs c s i)
    (tag : (s.g 2).setWidth 8 = 1) :
    ∃ t, Steps (ScanWrites c.stack) s t ∧ Found c t (num i) := by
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
  refine ⟨_,t,lastPC (s := s) a,?_,a.sp,a.bp,a.leaf,a.dir,a.last,a.buf,a.pos,?_,?_,tag⟩
  · change memLoad m (s.g 5 + 0xffffffffffffffb8) 64 = _
    exact (memLoad_memStore _ _ (by decide) (by decide) (s.g 15 + 256)).trans addr
  · change memLoad m (s.g 5 + 0xffffffffffffffc0) 64 = _
    unfold m
    rw [loc,loc1,apart _ (by omega) (by omega) (by omega),a.mem.r14]
  · change memLoad m (s.g 5 + 0xffffffffffffffc8) 64 = _
    unfold m
    rw [loc,loc2,apart _ (by omega) (by omega) (by omega),a.mem.r15]

private theorem advance (pc : s.pc = 0x204186) (a : ScanRegs c s i) (l : i < 256) :
    ∃ t, Steps (ScanWrites c.stack) s t ∧ ScanRegs c t (i+1) ∧ t.g 2 = s.g 2 ∧
      ((t.pc = 0x204196 ∧ i+1 = 256) ∨ (t.pc = 0x204110 ∧ i+1 < 256)) := by
  have z := Steps.refl (ScanWrites c.stack) s
  have b := z.next i204186 pc trivial
  have d := b.next i20418d rfl trivial
  have e := d.next i204190 rfl rfl
  have plus : s.g 15 + 1 = num (i+1) - 256 := by
    rw [a.counter,← num_inc,BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,
      BitVec.add_assoc,BitVec.add_comm (-(256 : Word)),BitVec.add_assoc]
  refine ⟨_,e,⟨a.mem,a.sp,a.bp,a.leaf,a.dir,a.last,a.buf,a.pos,?_,plus⟩,rfl,?_⟩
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
    (a : ScanRegs c s i) (l : i < 256) :
    ∃ t v, Steps (ScanWrites c.stack) s t ∧ Found c t v ∧ First c.matchAt i v := by
  obtain ⟨t,z,b,tag,ans⟩ := iteration pc a l
  rcases ans with ⟨p,yes⟩|⟨p,no⟩
  · obtain ⟨u,g,h⟩ := endHit p b tag
    exact ⟨_,_,z.trans g,h,.inr ⟨i,Nat.le_refl _,l,rfl,yes,by intros; omega⟩⟩
  obtain ⟨u,y,d,eq,next⟩ := advance p b l
  rcases next with ⟨q,done⟩|⟨q,lt⟩
  · obtain ⟨v,f,h⟩ := endMiss q d (by rw [eq,tag])
    exact ⟨_,_,(z.trans y).trans f,h,skip no (.inl ⟨rfl,by intros; omega⟩)⟩
  obtain ⟨v,idx,f,h,first⟩ := scanLoop q d lt
  exact ⟨v,idx,(z.trans y).trans f,h,skip no first⟩
termination_by 256 - i

def capture (s : View) (n : Nat) : Scan :=
  ⟨s.ram,s.g 4,(s.g 8).setWidth 32,s.g 3,n,(s.g 11).setWidth 8,s.g 12,s.g 13,
    memLoad s.ram (s.g 4 + num 40) 64,memLoad s.ram (s.g 4 + num 32) 64⟩

abbrev Bytes := List Byte
def slotWord : Option Nat → Word
  | none => 0xffffffff
  | some i => num i

def Earliest (test : Nat → Prop) (i endAt : Nat) : Option Nat → Prop
  | none => ∀ j, i ≤ j → j < endAt → ¬ test j
  | some k => i ≤ k ∧ k < endAt ∧ test k ∧ ∀ j, i ≤ j → j < k → ¬ test j

def seek (test : Nat → Bool) (i : Nat) : Nat → Option Nat
  | 0 => none
  | n+1 => if test i then some i else seek test (i+1) n

private theorem seek_first (test : Nat → Bool) (i n : Nat) :
    Earliest (fun j => test j) i (i+n) (seek test i n) := by
  induction n generalizing i with
  | zero => intro j lo hi; omega
  | succ n ih =>
    rw [seek]
    split
    next h => exact ⟨Nat.le_refl _,by omega,h,by intros; omega⟩
    next no =>
      have z := ih (i+1)
      rw [show i+1+n = i+(n+1) by omega] at z
      cases e : seek test (i+1) n <;> rw [e] at z
      · intro j lo hi
        by_cases eq : j = i
        · exact eq.symm ▸ no
        exact z j (by omega) hi
      · obtain ⟨lo,hi,t,u⟩ := z
        refine ⟨by omega,hi,t,?_⟩
        intro j l h
        by_cases eq : j = i
        · exact eq.symm ▸ no
        exact u j (by omega) h

def selectSlot (test : Nat → Bool) := seek test 1 255

theorem select_first (test : Nat → Bool) :
    Earliest (fun j => test j) 1 256 (selectSlot test) := seek_first test 1 255

private theorem First.agree {test : Nat → Prop} {v : Word} {o : Option Nat}
    (x : First test 1 v) (y : Earliest test 1 256 o) : v = slotWord o := by
  cases o with
  | none =>
    rcases x with ⟨e,_⟩|⟨j,lo,hi,_,t,_⟩
    · exact e
    · exact False.elim (y j lo hi t)
  | some k =>
    obtain ⟨lo,hi,t,u⟩ := y
    rcases x with ⟨_,absent⟩|⟨j,l,h,e,test',first⟩
    · exact False.elim (absent k lo hi t)
    · have a : ¬j < k := fun lt => u j l lt test'
      have b : ¬k < j := fun lt => first k lo lt t
      rw [show k = j by omega]
      exact e

def keyByte (xs : Bytes) (i : Nat) : Byte := xs[i]?.getD 0

def isChild (m : Ram) (d : Dword) (i : Nat) : Bool :=
  ino m i != 0 && links m i != 0 && parent m i == d

def spells (m : Ram) (i : Nat) (xs : Bytes) : Bool :=
  (List.range (xs.length+1)).all fun j => atByte m (name i) j == keyByte xs j

def childSlot (m : Ram) (d : Dword) (xs : Bytes) :=
  selectSlot fun i => isChild m d i && spells m i xs

theorem isChild_iff (m : Ram) (d : Dword) (i : Nat) :
    isChild m d i = true ↔ Child m d i := by
  simp [isChild,Child,and_assoc]

theorem childSlot_first (m : Ram) (d : Dword) (xs : Bytes) :
    Earliest (fun i => Child m d i ∧ ∀ j, j ≤ xs.length →
      atByte m (name i) j = keyByte xs j) 1 256 (childSlot m d xs) := by
  have h := select_first (fun i => isChild m d i && spells m i xs)
  have e : (fun i => (isChild m d i && spells m i xs) = true) =
      (fun i => Child m d i ∧ ∀ j, j ≤ xs.length → atByte m (name i) j = keyByte xs j) := by
    funext i
    simp [isChild_iff,spells,List.all_eq_true,Nat.lt_succ_iff]
  rw [e] at h
  exact h

def HoldsName (m : Ram) (a : Word) (xs : Bytes) :=
  ∀ j, j ≤ xs.length → atByte m a j = keyByte xs j

theorem lookup_agrees {xs : Bytes} {v : Word} (a : HoldsName c.mem c.leaf xs)
    (len : c.len = xs.length) (h : First c.matchAt 1 v) :
    v = slotWord (childSlot c.mem c.dir xs) := by
  apply h.agree
  have eq : c.matchAt = (fun i => Child c.mem c.dir i ∧ ∀ j, j ≤ xs.length →
      atByte c.mem (name i) j = keyByte xs j) := by
    funext i
    unfold Scan.matchAt Matches Same
    rw [len]
    apply propext
    apply and_congr_right
    intro _
    exact ⟨fun f j hj => (f j (Nat.zero_le _) hj).trans (a j hj),
      fun f j _ hj => (f j hj).trans (a j hj).symm⟩
  rw [eq]
  exact childSlot_first _ _ _

structure UserPath (m : Ram) (who : Fin 16) (src : Word) (xs : Bytes) : Prop where
  bound : xs.length < 256
  nz : ∀ i < xs.length, keyByte xs i ≠ 0
  mapped : ∀ i ≤ xs.length, userChar m who (src + num i) = some (keyByte xs i)

variable {who : Fin 16} {src dst : Word} {xs : Bytes}

private theorem keyEnd (xs : Bytes) : keyByte xs xs.length = 0 := by simp [keyByte]

private theorem prefix_bound {j : Nat} (path : UserPath m who src xs)
    (p : Prefix m m' who src dst j) : j ≤ xs.length := by
  by_cases h : xs.length < j
  · obtain ⟨b,e,nz,_⟩ := p _ h
    rw [path.mapped _ (Nat.le_refl _),keyEnd,Option.some.injEq] at e
    exact False.elim (nz e.symm)
  omega

theorem copied_name {count : Nat} {rv : Word} (path : UserPath m who src xs)
    (z : StringReply m m' who src dst 256 count rv) :
    count = xs.length+1 ∧ rv = num xs.length ∧ HoldsName m' dst xs := by
  cases z with
  | exhausted p => have := prefix_bound path p; have := path.bound; omega
  | fault l p f =>
    rw [path.mapped _ (prefix_bound path p)] at f
    contradiction
  | @done j l p endAt stop =>
    have le := prefix_bound path p
    rw [path.mapped j le,Option.some.injEq] at endAt
    have e : j = xs.length := by
      have : ¬j < xs.length := fun lt => path.nz _ lt endAt
      omega
    subst j
    refine ⟨rfl,rfl,?_⟩
    intro i hi
    by_cases h : i = xs.length
    · rw [h,keyEnd]; exact stop
    obtain ⟨b,read,_,written⟩ := p i (by omega)
    rw [path.mapped i hi,Option.some.injEq] at read
    exact written.trans read.symm

def up (m : Ram) (i : Nat) := (parent m i).toNat
def uid (m : Ram) (who : Fin 16) := memLoad m (Roles.procAddr who + 0x2bc) 32
def cwd (m : Ram) (who : Fin 16) := (memLoad m (Roles.procAddr who + 0x2d4) 32).toNat
def hasFs (m : Ram) (who : Fin 16) := memLoad m (Roles.procAddr who + 0x2c4) 32 ≠ 0

structure Tree (m : Ram) : Prop where
  root : up m 0 = 0
  bound : ∀ i, i < 256 → up m i < 256
  acyclic : ∃ rank : Nat → Nat, (∀ i, i < 256 → rank i < 256) ∧
    ∀ i, i < 256 → i ≠ 0 → rank (up m i) < rank i

def components (xs : Bytes) : List Bytes :=
  (xs.splitOn 0x2f).filter (fun ys => !ys.isEmpty)

def origin (m : Ram) (who : Fin 16) (xs : Bytes) :=
  if keyByte xs 0 = 0x2f then 0 else cwd m who

def checkDir (m : Ram) (who : Fin 16) (dir : Nat) :=
  dirCheck (mode m dir) (owner m dir) (uid m who)

inductive Resolution where
  | error (code : Word)
  | ok (dir : Nat) (target : Option Nat) (leaf : Bytes)
  deriving DecidableEq

def self (m : Ram) (i : Nat) := Resolution.ok (up m i) (some i) []

def choose (m : Ram) (dir : Nat) (part : Bytes) : Option Nat :=
  if part = [0x2e] then some dir else
  if part = [0x2e,0x2e] then some (up m dir) else
  childSlot m (BitVec.ofNat 32 dir) part

def finishLeaf (m : Ram) (dir : Nat) (part : Bytes) : Resolution :=
  if part = [0x2e] then self m dir else
  if part = [0x2e,0x2e] then self m (up m dir) else
  .ok dir (childSlot m (BitVec.ofNat 32 dir) part) part

def walk (m : Ram) (who : Fin 16) (dir : Nat) : List Bytes → Resolution
  | [] => self m dir
  | x :: rest =>
      if 60 < x.length then .error einval else
      if checkDir m who dir ≠ 0 then .error (checkDir m who dir) else
      if rest.isEmpty then finishLeaf m dir x else
      match choose m dir x with
      | none => .error enoent
      | some j => walk m who j rest

def resolvePath (m : Ram) (who : Fin 16) (xs : Bytes) : Resolution :=
  if 256 ≤ xs.length then .error einval else
  if xs.isEmpty then .error enoent else
  walk m who (origin m who xs) (components xs)

def WellFormed : Resolution → Prop
  | .error e => e = einval ∨ e = enoent ∨ e = enotdir ∨ e = eacces
  | .ok dir target leaf =>
    dir < 256 ∧ (∀ j, target = some j → j < 256) ∧ leaf.length ≤ 60

private theorem check_error (m : Ram) (who : Fin 16) (i : Nat)
    (h : checkDir m who i ≠ 0) : checkDir m who i = enotdir ∨ checkDir m who i = eacces := by
  unfold checkDir dirCheck at *
  split <;> rename_i h1
  · rw [ite_eq_left h1] at h
    split <;> rename_i h2
    · exact False.elim (h (ite_eq_left h2))
    · exact .inr rfl
  · exact .inl rfl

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

private theorem self_ok (a : Tree m) (l : i < 256) : WellFormed (self m i) :=
  ⟨a.bound i l,fun _ eq => Option.some.inj eq ▸ l,by decide⟩

theorem walk_bounded (a : Tree m) (l : i < 256) (parts : List Bytes) :
    WellFormed (walk m who i parts) := by
  induction parts generalizing i with
  | nil => exact self_ok a l
  | cons x rest ih =>
    rw [walk]
    split
    · exact Or.inl rfl
    rename_i short
    split
    next no => exact Or.inr (Or.inr (check_error _ _ _ no))
    split
    · unfold finishLeaf
      split
      · exact self_ok a l
      split
      · exact self_ok a (a.bound i l)
      exact ⟨l,child_bounded _ _ _,by omega⟩
    split
    · exact Or.inr (Or.inl rfl)
    next j h => exact ih (choose_bounded a l x h)

theorem resolve_bounded (a : Tree m) (l : cwd m who < 256) (xs : Bytes) :
    WellFormed (resolvePath m who xs) := by
  unfold resolvePath
  split
  · exact Or.inl rfl
  split
  · exact Or.inr (Or.inl rfl)
  apply walk_bounded a
  unfold origin
  split
  · decide
  exact l

def readBytes (m : Ram) (x : Word) (n : Nat) :=
  (List.range n).map (atByte m x)

def executable (m : Ram) (who : Fin 16) (i : Nat) : Bool :=
  (0xf000#32 &&& mode m i) == 0x8000 && execAllowed (mode m i) (owner m i) (uid m who)

def execResult (m : Ram) (who : Fin 16) (out : Word) : Resolution → Word × Ram
  | .error e => (e,m)
  | .ok _ none _ => (enoent,m)
  | .ok _ (some i) _ => if executable m who i then
      (0,memStore m out (BitVec.ofNat 32 i)) else (eacces,m)

theorem exec_success (a : Tree m) (l : cwd m who < 256) (xs : Bytes) (out : Word) :
    (execResult m who out (resolvePath m who xs)).1 = 0 ↔
      ∃ d i leaf, resolvePath m who xs = .ok d (some i) leaf ∧ i < 256 ∧
        executable m who i = true ∧
        memLoad (execResult m who out (resolvePath m who xs)).2 out 32 = BitVec.ofNat 32 i := by
  have b := resolve_bounded a l xs
  cases h : resolvePath m who xs with
  | error e =>
    rw [h] at b
    change e = einval ∨ e = enoent ∨ e = enotdir ∨ e = eacces at b
    rcases b with rfl|rfl|rfl|rfl <;> simp [execResult,einval,enoent,enotdir,eacces]
  | ok d target leaf =>
    rw [h] at b
    cases target with
    | none => simp [execResult,enoent]
    | some i =>
      by_cases yes : executable m who i = true
      · refine ⟨fun _ => ⟨d,i,leaf,rfl,b.2.1 _ rfl,yes,?_⟩,fun _ => ?_⟩ <;>
          rw [execResult,ite_eq_left yes]
        · exact memLoad_memStore _ _ (by decide) (by decide) _
      · simp [execResult,yes,eacces]

def enospc : Word := 0xffffffffffffffe4
def freeSlot (m : Ram) := selectSlot fun i => ino m i == 0

theorem free_first (m : Ram) : Earliest (fun i => ino m i = 0) 1 256 (freeSlot m) := by
  have h := select_first (fun i => ino m i == 0)
  have eq : (fun i => (ino m i == 0) = true) = (fun i => ino m i = 0) := by
    funext i; exact propext beq_iff_eq
  rw [eq] at h
  exact h

def strideAt (x : Word) : Word := BitVec.ofInt 64 (x.toInt * (0x2068#64).toInt)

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

def SlotExit (s : View) (v : Word) :=
  (v = 0xffffffff ∧ s.pc = 0x20462d ∧ s.g 0 = enospc) ∨
  ∃ i, i < 256 ∧ v = num i ∧ s.pc = 0x2046f7 ∧ s.g 13 = v ∧
    s.g 3 + 0x222ae0 = base i ∧ s.g 12 = name i ∧ s.g 15 = 0

private theorem allocFull (pc : s.pc = 0x204796) :
    ∃ t, Steps (fun _ => False) s t ∧ t.ram = s.ram ∧ t.g 4 = s.g 4 ∧ t.g 5 = s.g 5 ∧
      SlotExit t 0xffffffff := by
  have p := Steps.refl (fun _ => False) s
  have q := p.next i204796 pc trivial
  have u := q.next i20479d rfl trivial
  have v := u.next i2047ae rfl trivial
  have x := v.next i2047b1 rfl trivial
  have y := x.next i2047b5 rfl trivial
  have z := y.next i2047b8 rfl trivial
  have neg : BitVec.sshiftRight (0xffffffffffffffe4#64) 63 &&& 0xffffffffffffffe4#64 = enospc := by decide
  exact ⟨_,z,rfl,rfl,rfl,.inl ⟨rfl,rfl,neg⟩⟩

set_option maxHeartbeats 320000 in
private theorem allocLoop {s : View} {i : Nat} (pc : s.pc = 0x2046e0) (d : Data s.ram)
    (idx : s.g 13 = num i) (ptr : s.g 12 = name i) (lt : i < 256) (fuel : Nat) (eqFuel : i+fuel = 256) :
    ∃ t v, Steps (fun _ => False) s t ∧ t.ram = s.ram ∧ t.g 4 = s.g 4 ∧ t.g 5 = s.g 5 ∧
      First (fun j => ino s.ram j = 0) i v ∧ SlotExit t v := by
  induction fuel generalizing s i with
  | zero => omega
  | succ fuel ih =>
    have addr := slotAddr lt idx
    have val : memLoad s.ram (strideAt (s.g 13) + 0x222ae0) 64 = ino s.ram i := by rw [addr]; rfl
    have z := Steps.refl (fun _ => False) s
    have b := z.next i2046e0 pc trivial
    have c := b.next i2046e7 rfl (by
      change Readable _ (strideAt (s.g 13) + 0x222ae0) 8
      rw [addr]
      have := baseNat lt
      refine d.rd ?_ (by omega) (by omega)
      rfl)
    have e := c.next i2046ee rfl trivial
    have f := e.next i2046f1 rfl rfl
    let w := memLoad s.ram (strideAt (s.g 13) + 0x222ae0) 64
    have br : (if !((w &&& w) == 0) then 0x20477a#64 else 0x2046f7) =
        (if ino s.ram i = 0 then 0x2046f7 else 0x20477a) := by
      unfold w; rw [val]; simp <;> rfl
    by_cases free : ino s.ram i = 0
    · exact ⟨_,num i,f,rfl,rfl,rfl,.inr ⟨i,Nat.le_refl _,lt,rfl,free,by intros; omega⟩,
        .inr ⟨i,lt,rfl,br.trans (ite_eq_left free),idx,addr,ptr,val.trans free⟩⟩
    have g := f.next i20477a (br.trans (ite_eq_right free)) trivial
    have h := g.next i20477d rfl rfl
    have br2 : (if ((w &&& w) == 0) then 0x2047ab#64 else 0x20477f) = 0x20477f := by
      unfold w; rw [val]; simp; exact free
    have j := h.next i20477f br2 trivial
    have k := j.next i204782 rfl trivial
    have l := k.next i204789 rfl trivial
    have p := l.next i204790 rfl rfl
    have nxt : s.g 13 + 1 = num (i+1) := by rw [idx,num_inc]
    have nextp : s.g 12 + 0x2068 = name (i+1) := by rw [ptr,nameNext]
    have br3 : (if !(condHolds 4 (cmpSpec (s.g 13 + 1) 0x100#64))
        then 0x2046e0#64 else 0x204796) = (if i+1 = 256 then 0x204796 else 0x2046e0) := by
      rw [nxt,condHolds_4,cmpSpec_ZF]
      have eq : (num (i+1) == 0x100#64) = decide (i+1 = 256) := by
        rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj,num_small (by omega)]
        rfl
      rw [eq]; simp
    by_cases done : i+1 = 256
    · have tail {v : View} (st : Steps (fun _ => False) s v) (hp : v.pc = 0x204796)
          (mem : v.ram = s.ram) (sp : v.g 4 = s.g 4) (bp : v.g 5 = s.g 5) :
          ∃ t val, Steps (fun _ => False) s t ∧ t.ram = s.ram ∧ t.g 4 = s.g 4 ∧ t.g 5 = s.g 5 ∧
            First (fun j => ino s.ram j = 0) i val ∧ SlotExit t val := by
        obtain ⟨t,run,m,g,b,x⟩ := allocFull hp
        exact ⟨_,_,st.trans run,m.trans mem,g.trans sp,b.trans bp,
          skip free (.inl ⟨rfl,by intros; omega⟩),x⟩
      exact tail p (br3.trans (ite_eq_left done)) rfl rfl rfl
    let v := i204790.step (i204789.step (i204782.step (i20477f.step (i20477d.step (i20477a.step
      (i2046f1.step (i2046ee.step (i2046e7.step (i2046e0.step s)))))))))
    obtain ⟨t,v',run,mem,sp,bp,first,y⟩ := ih (s := v) (i := i+1)
      (br3.trans (ite_eq_right done)) d nxt nextp (by omega) (by omega)
    exact ⟨t,v',p.trans run,mem,sp,bp,skip free first,y⟩

abbrev Destination := Nat → Word
def writeAt (m : Ram) (dst : Destination) (i : Nat) : Bytes → Ram
  | [] => m
  | b :: bs => writeAt (memStore m (dst i) b) dst (i+1) bs

def ImageAt (m : Ram) (dst : Destination) (xs : Bytes) :=
  ∀ j, j < xs.length → memLoad m (dst j) 8 = keyByte xs j

def Outside (m m' : Ram) (P : Word → Prop) :=
  ∀ x : Word, ¬P x → m'[x]? = m[x]?

private theorem Outside.trans {m'' : Ram} (a : Outside m m' P) (b : Outside m' m'' P) :
    Outside m m'' P := fun x h => (b x h).trans (a x h)

private theorem Outside.store {v : BitVec n} (x : Word) (h : ∀ j < n/8, P (x + num j)) :
    Outside m (memStore m x v) P := by
  intro z off
  exact memStore_getElem?_of_ne _ _ _ _ fun j hj eq => off (eq ▸ h j hj)

private theorem Outside.read (h : Outside m m' P) (x : Word) (bits : Nat)
    (off : ∀ j < bits/8, ¬P (x + num j)) : memLoad m' x bits = memLoad m x bits :=
  memLoad_eq_of_bytes _ _ _ _ fun j hj => h _ (off j hj)

variable {addr : Destination}

def linear (x : Word) (i : Nat) := x + num i

def leBytes {bits : Nat} (v : BitVec bits) : Bytes :=
  (List.range (bits/8)).map fun j => (v >>> (8*j)).setWidth 8

private theorem leLen {bits : Nat} (v : BitVec bits) : (leBytes v).length = bits / 8 := by
  simp [leBytes]

def statBytes (m : Ram) (i : Nat) : Bytes :=
  leBytes (1#64) ++ leBytes (ino m i) ++ leBytes (mode m i) ++ leBytes (owner m i) ++
  leBytes (if mode m i &&& 0xf000 = 0x4000 then (0 : Word) else size m i)

theorem stat_size (m : Ram) (i : Nat) : (statBytes m i).length = 32 := by
  simp only [statBytes,List.length_append,leLen]

def send (m : Ram) (addr : Destination) (bytes : Bytes) (ok : Bool) (rv : Word) : Word × Ram :=
  if ok then (rv,writeAt m addr 0 bytes) else (eft,m)

def statResult (m : Ram) (addr : Destination) (ok : Bool) : Resolution → Word × Ram
  | .error e => (e,m)
  | .ok _ none _ => (enoent,m)
  | .ok _ (some i) _ => send m addr (statBytes m i) ok 0

def statCall (m : Ram) (who : Fin 16) (xs : Bytes) (addr : Destination) (ok : Bool) : Word × Ram :=
  if memLoad m (Roles.procAddr who + 0x2c4) 32 = 0 then (eacces,m)
  else statResult m addr ok (resolvePath m who xs)

def eperm : Word := 0xffffffffffffffff

def chmodResult (m : Ram) (who : Fin 16) (req : Dword) : Resolution → Word × Ram
  | .error e => (e,m)
  | .ok _ none _ => (enoent,m)
  | .ok _ (some i) _ => if uid m who = owner m i then
      (0,memStore m (base i + 16) (chmodBits (mode m i) req)) else (eperm,m)

def chmodCall (m : Ram) (who : Fin 16) (xs : Bytes) (req : Dword) : Word × Ram :=
  if memLoad m (Roles.procAddr who + 0x2c4) 32 = 0 then (eacces,m)
  else chmodResult m who req (resolvePath m who xs)

private theorem Outside.confined {e : Edit} (h : Outside m m' e.contains) (cf : ConfinedFds m) :
    ConfinedFds m' := by
  intro s j d w val
  have bound := fdAddr_bounds s j
  have off : ∀ i < 4, ¬e.contains (fdAddr s j + num i) := by
    intro i hi hit
    have := Pipes.small_add (a := fdAddr s j) (i := i) (by omega)
    unfold num at hit
    have := editBounds hit
    omega
  unfold fdOfile at val
  rw [h.read _ _ (fun i hi => off i (by omega))] at val
  unfold fdFlags
  rw [h.read _ _ (by
    intro i hi hit
    have := fdFlagsAddr_val s j
    have := Pipes.small_add (a := fdFlagsAddr s j) (i := i) (by omega)
    unfold num at hit
    have := editBounds hit
    omega)]
  exact cf s j d w val

theorem chmod_exact {d : Nat} {leaf : Bytes} (cap : hasFs m who)
    (found : resolvePath m who xs = .ok d (some i) leaf) (lt : i < 256) (req : Dword) :
    let ans := chmodCall m who xs req
    (ans.1 = 0 ↔ uid m who = owner m i) ∧
    (ans.1 = 0 → mode ans.2 i = (mode m i &&& 0xf000) ||| (req &&& 0x1ff)) ∧
    (uid m who ≠ owner m i → ans = (eperm,m)) ∧
    Outside m ans.2 (Edit.contains (.mode ⟨i,lt⟩)) ∧ (ConfinedFds m → ConfinedFds ans.2) := by
  unfold chmodCall
  rw [ite_eq_right cap,found,chmodResult]
  by_cases e : uid m who = owner m i
  · rw [ite_eq_left e]
    have fr : Outside m (memStore m (base i + 16) (chmodBits (mode m i) req))
        (Edit.contains (.mode ⟨i,lt⟩)) := by
      apply Outside.store
      intro j hj
      have a := baseNat lt
      have b : (base i + 16).toNat = (base i).toNat + 16 := displaced _ 16 (by omega)
      have c := displaced (base i + 16) j (by omega)
      change 0x222ae0 + i * 0x2068 + 16 ≤ _ ∧ _ < 0x222ae0 + i * 0x2068 + 20
      omega
    refine ⟨⟨fun _ => e,fun _ => rfl⟩,fun _ => ?_,fun no => False.elim (no e),fr,fr.confined⟩
    change memLoad (memStore m (base i + 16) _) (base i + 16) 32 = _
    rw [memLoad_memStore _ _ (by decide) (by decide),chmodBits,BitVec.or_comm,BitVec.and_comm (0xf000 : Dword)]
  · rw [ite_eq_right e]
    exact ⟨⟨fun h => False.elim ((by decide : eperm ≠ 0) h),fun h => False.elim (e h)⟩,
      fun h => False.elim ((by decide : eperm ≠ 0) h),fun _ => rfl,fun _ _ => rfl,id⟩

def nodeName (m : Ram) (i : Nat) := (readBytes m (name i) 60).takeWhile (· != 0)

theorem name_length (m : Ram) (i : Nat) : (nodeName m i).length ≤ 60 := by
  unfold nodeName
  have bound (bs : Bytes) : (bs.takeWhile (· != 0)).length ≤ bs.length := by
    induction bs with
    | nil => exact Nat.le_refl _
    | cons b bs ih =>
      simp only [List.takeWhile_cons,List.length_cons]
      split
      · exact Nat.succ_le_succ ih
      · exact Nat.zero_le _
  exact Nat.le_trans (bound _) (by simp [readBytes])

inductive ParentPath (m : Ram) : Nat → Bytes → Prop
  | root : ParentPath m 0 []
  | step {i : Nat} {xs : Bytes} : i < 256 → i ≠ 0 → ParentPath m (up m i) xs →
      ParentPath m i (xs ++ [0x2f] ++ nodeName m i)

def ascend (m : Ram) (i : Nat) : Nat → Option Bytes
  | 0 => if i = 0 then some [] else none
  | n+1 => if i = 0 then some [] else
      (ascend m (up m i) n).map (fun path => path ++ [0x2f] ++ nodeName m i)

private theorem ascend_spec (a : Tree m) (rank : Nat → Nat)
    (dec : ∀ j, j < 256 → j ≠ 0 → rank (up m j) < rank j)
    (l : i < 256) (b : rank i ≤ n) :
    ∃ path, ascend m i n = some path ∧ ParentPath m i path := by
  induction n generalizing i with
  | zero =>
    have root : i = 0 := by
      by_cases e : i = 0
      · exact e
      have := dec i l e
      omega
    subst i
    exact ⟨[],rfl,.root⟩
  | succ n ih =>
    by_cases e : i = 0
    · subst i; exact ⟨[],rfl,.root⟩
    have := dec i l e
    obtain ⟨xs,h,p⟩ := ih (a.bound i l) (by omega)
    refine ⟨_,?_,.step l e p⟩
    rw [ascend,ite_eq_right e,h]; rfl

theorem cwd_chain (a : Tree m) (l : i < 256) :
    ∃ path, ascend m i 256 = some path ∧ ParentPath m i path := by
  obtain ⟨rank,b,d⟩ := a.acyclic
  exact ascend_spec a rank d l (Nat.le_of_lt (b i l))

def canonical (i : Nat) (path : Bytes) : Bytes :=
  if i = 0 then [0x2f,0] else path ++ [0]

def cwdCall (m : Ram) (who : Fin 16) (addr : Destination) (cap : Nat) (ok : Bool) : Word × Ram :=
  let i := cwd m who
  if memLoad m (Roles.procAddr who + 0x2c4) 32 = 0 then (eacces,m)
  else if links m i = 0 then (enoent,m) else
  match ascend m i 256 with
  | none => (enoent,m)
  | some xs =>
    let bytes := canonical i xs
    if bytes.length > 256 ∨ bytes.length > cap then (einval,m)
    else send m addr bytes ok (num bytes.length)

def Eligible (m : Ram) (dir : Dword) (off : Word) (i : Nat) : Prop :=
  Child m dir i ∧ off.toNat < (ino m i).toNat

def candidate (m : Ram) (dir : Dword) (off : Word) (i : Nat) :=
  isChild m dir i && decide (off.toNat < (ino m i).toNat)

def leastId (m : Ram) (dir : Dword) (off : Word) (i : Nat) : Nat → Option Nat
  | 0 => none
  | n+1 =>
      let tail := leastId m dir off (i+1) n
      if candidate m dir off i then
        match tail with
        | none => some i
        | some j => if (ino m i).toNat ≤ (ino m j).toNat then some i else some j
      else tail

def Precedes (m : Ram) (i j : Nat) :=
  (ino m i).toNat < (ino m j).toNat ∨ (ino m i = ino m j ∧ i ≤ j)

def Minimum (m : Ram) (dir : Dword) (off : Word) (lo hi : Nat) : Option Nat → Prop
  | none => ∀ j, lo ≤ j → j < hi → ¬ Eligible m dir off j
  | some i => lo ≤ i ∧ i < hi ∧ Eligible m dir off i ∧
      ∀ j, lo ≤ j → j < hi → Eligible m dir off j → Precedes m i j

private theorem leastId_min (m : Ram) (d : Dword) (off : Word) (i n : Nat) :
    Minimum m d off i (i+n) (leastId m d off i n) := by
  induction n generalizing i with
  | zero => intro j lo hi; omega
  | succ n ih =>
    have rest := ih (i+1)
    rw [show i+1+n = i+(n+1) by omega] at rest
    have check : candidate m d off i = true ↔ Eligible m d off i := by
      simp only [candidate, Bool.and_eq_true, isChild_iff, decide_eq_true_eq, Eligible]
    rw [leastId]
    by_cases yes : candidate m d off i = true
    · rw [ite_eq_left yes]
      have hit := check.mp yes
      cases eq : leastId m d off (i+1) n <;> rw [eq] at rest
      · refine ⟨Nat.le_refl _,by omega,hit,?_⟩
        intro j l h e
        by_cases same : i = j
        · exact .inr ⟨congrArg (ino m) same,l⟩
        exact False.elim (rest j (by omega) h e)
      · rename_i k
        obtain ⟨lk,hk,ok,best⟩ := rest
        change Minimum _ _ _ _ _ (if _ then _ else _)
        split
        next cmp =>
          refine ⟨Nat.le_refl _,by omega,hit,?_⟩
          intro j l h e
          by_cases same : i = j
          · exact .inr ⟨congrArg (ino m) same,l⟩
          have win := best j (by omega) h e
          unfold Precedes at win ⊢
          have bound : (ino m k).toNat ≤ (ino m j).toNat := by
            rcases win with lt|⟨eq,_⟩
            · omega
            · rw [eq]; exact Nat.le_refl _
          by_cases lt : (ino m i).toNat < (ino m j).toNat
          · exact .inl lt
          exact .inr ⟨BitVec.eq_of_toNat_eq (by omega),l⟩
        next cmp =>
          refine ⟨by omega,hk,ok,?_⟩
          intro j l h e
          by_cases same : i = j
          · subst j; exact .inl (by omega)
          exact best j (by omega) h e
    · rw [ite_eq_right yes]
      have no := mt check.mpr yes
      cases eq : leastId m d off (i+1) n <;> rw [eq] at rest
      · intro j l h e
        have : j ≠ i := fun eq => no (eq ▸ e)
        exact rest j (by omega) h e
      · obtain ⟨l,h,e,best⟩ := rest
        refine ⟨by omega,h,e,?_⟩
        intro j lj hj z
        have : j ≠ i := fun eq => no (eq ▸ z)
        exact best j (by omega) hj z

def nextChild (m : Ram) (dir : Dword) (off : Word) := leastId m dir off 1 255

theorem next_child_minimum (m : Ram) (dir : Dword) (off : Word) :
    Minimum m dir off 1 256 (nextChild m dir off) :=
  leastId_min m dir off 1 255

def enumerate (m : Ram) (dir : Dword) (off : Word) : Nat → List Nat × Word
  | 0 => ([],off)
  | n+1 =>
    match nextChild m dir off with
    | none => ([],off)
    | some i =>
      let rest := enumerate m dir (ino m i) n
      (i :: rest.1,rest.2)

inductive Enumeration (m : Ram) (d : Dword) : Word → Nat → List Nat → Word → Prop
  | full (off : Word) : Enumeration m d off 0 [] off
  | eof {off : Word} {n : Nat} : Minimum m d off 1 256 none → Enumeration m d off (n+1) [] off
  | more {off last : Word} {n i : Nat} {is : List Nat} :
      Minimum m d off 1 256 (some i) → Enumeration m d (ino m i) n is last →
      Enumeration m d off (n+1) (i::is) last

theorem enumeration_complete (m : Ram) (d : Dword) (off : Word) (n : Nat) :
    Enumeration m d off n (enumerate m d off n).1 (enumerate m d off n).2 := by
  induction n generalizing off with
  | zero => exact .full off
  | succ n ih =>
    have h := next_child_minimum m d off
    rw [enumerate]
    cases e : nextChild m d off <;> rw [e] at h
    · exact .eof h
    · exact .more h (ih _)

theorem Enumeration.bound {d : Dword} {off last : Word} {is : List Nat}
    (h : Enumeration m d off n is last) : is.length ≤ n := by
  induction h with
  | full => exact Nat.le_refl _
  | eof => exact Nat.zero_le _
  | more _ _ ih => exact Nat.succ_le_succ ih

def record (m : Ram) (i : Nat) : Bytes :=
  let nm := nodeName m i
  leBytes (ino m i) ++ leBytes (72#16) ++
    [if mode m i &&& 0xf000 = 0x4000 then 4 else 8] ++ nm ++ List.replicate (61-nm.length) 0

theorem record_size (m : Ram) (i : Nat) : (record m i).length = 72 := by
  have := name_length m i
  simp only [record,List.length_append,leLen,List.length_cons,List.length_nil,List.length_replicate]
  omega

def pack (m : Ram) (is : List Nat) := is.flatMap (record m)

theorem pack_size (m : Ram) (is : List Nat) : (pack m is).length = 72 * is.length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change (record m i ++ pack m is).length = _
    rw [List.length_append,record_size,ih,List.length_cons]
    omega

def capacity (count : Nat) := min count 4096 / 72
def fileOffset (m : Ram) (f : Fin 128) := memLoad m (ofileAddr f + 16) 64

def dentPage (m : Ram) (f : Fin 128) (count : Nat) :=
  enumerate m (ofileIdx m f) (fileOffset m f) (capacity count)

def dentResult (m : Ram) (f : Fin 128) (count : Nat) (addr : Destination) (ok : Bool) :
    Word × Ram :=
  if ofileKind m f ≠ 2 then (enotdir,m) else
  if count < 72 then (einval,m) else
  let page := dentPage m f count
  let bytes := pack m page.1
  if ok || bytes.isEmpty then
    (num bytes.length,memStore (writeAt m addr 0 bytes) (ofileAddr f + 16) page.2)
  else (eft,m)

def ebadf : Word := 0xfffffffffffffff7
def getdentsCall (m : Ram) (who : Fin 16) (fd count : Nat) (addr : Destination) (ok : Bool) :
    Word × Ram :=
  if memLoad m (Roles.procAddr who + 0x2c4) 32 = 0 then (eacces,m)
  else if valid : fd < 32 then
    let j := fdOfile m who ⟨fd,valid⟩
    if bound : 0 < j ∧ j ≤ 128 then dentResult m ⟨j-1,by omega⟩ count addr ok
    else (ebadf,m)
  else (ebadf,m)

def nextId (m : Ram) := memLoad m 0x4292e0 64
def mkdirBits (req : Dword) := (req &&& 0x1ff) ||| 0x4000

def freshBody (m : Ram) (i : Nat) (leaf : Bytes) :=
  let empty := writeAt m (linear (base i)) 0 (List.replicate 0x2068 0)
  writeAt empty (linear (name i)) 0 (leaf ++ [0])

def header (m : Ram) (i : Nat) (id : Word) (bits user dir : Dword) :=
  let r := memStore m (base i) id
  let r := memStore r (base i + 8) (0#64)
  let r := memStore r (base i + 16) bits
  let r := memStore r (base i + 20) user
  let r := memStore r (base i + 24) dir
  let r := memStore r (base i + 28) (1#32)
  memStore r 0x4292e0 (id+1)

def initDir (m : Ram) (who : Fin 16) (i dir : Nat) (leaf : Bytes) (req : Dword) :=
  header (freshBody m i leaf) i (nextId m) (mkdirBits req) (uid m who) (BitVec.ofNat 32 dir)

def mayCreate (m : Ram) (who : Fin 16) (dir : Nat) : Bool :=
  let bits := if uid m who = owner m dir then mode m dir >>> 6 else mode m dir
  (bits &&& 3) == 3

def eexist : Word := 0xffffffffffffffef
def mkdirResult (m : Ram) (who : Fin 16) (req : Dword) : Resolution → Word × Ram
  | .error e => (e,m)
  | .ok _ (some _) _ => (eexist,m)
  | .ok dir none leaf =>
    if leaf.isEmpty then (eexist,m) else
    if links m dir = 0 then (enoent,m) else
    if mayCreate m who dir then
      if nextId m = 0xffffffffffffffff then (enospc,m) else
      match freeSlot m with
      | none => (enospc,m)
      | some i => (0,initDir m who i dir leaf req)
    else (eacces,m)

def mkdirCall (m : Ram) (who : Fin 16) (xs : Bytes) (req : Dword) : Word × Ram :=
  if memLoad m (Roles.procAddr who + 0x2c4) 32 = 0 then (eacces,m)
  else mkdirResult m who req (resolvePath m who xs)

structure Initialized (m m' : Ram) (who : Fin 16) (i dir : Nat) (leaf : Bytes) (req : Dword) : Prop where
  id : ino m' i = nextId m
  length : size m' i = 0
  bits : mode m' i = mkdirBits req
  user : owner m' i = uid m who
  parentSlot : parent m' i = BitVec.ofNat 32 dir
  count : links m' i = 1
  next : nextId m' = nextId m + 1
  text : ImageAt m' (linear (name i)) (leaf ++ [0])
  existing : ∀ j, j < 256 → ino m j ≠ 0 → ∀ k, k < 0x2068 →
    m'[base j + num k]? = m[base j + num k]?
  confined : ConfinedFds m → ConfinedFds m'

def HeaderMask (i : Nat) (x : Word) :=
  RangeMask (base i) 32 x ∨ RangeMask 0x4292e0 8 x

set_option maxHeartbeats 150000

structure Window (m : Ram) (sp : Word) : Prop where
  lo : 0x1200000 + 280 ≤ sp.toNat
  hi : sp.toNat + 8 ≤ 0x1600000
  stack : Live m (sp.toNat - 280) (sp.toNat + 8)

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

inductive Caller where
  | exec | stat | chmod | mkdir
  deriving DecidableEq

def Caller.entry : Caller → Word
  | .exec => 0x205010
  | .stat => 0x204250
  | .chmod => 0x204310
  | .mkdir => 0x2045f0

def Caller.back : Caller → Word
  | .exec => 0x205039
  | .stat => 0x204282
  | .chmod => 0x204342
  | .mkdir => 0x204628

def Caller.depth : Caller → Nat
  | .exec | .chmod => 48
  | .stat => 80
  | .mkdir => 96

def Caller.epilogue : Caller → Word
  | .exec => 0x20503e
  | .stat => 0x204302
  | .chmod => 0x204347
  | .mkdir => 0x20462d

def Caller.enabled (c : Caller) (m : Ram) (proc : Word) :=
  c ≠ .exec → LowArea m (proc + 0x2c4) 4 ∧ memLoad m (proc + 0x2c4) 32 ≠ 0

private theorem depthBounds (c : Caller) : 8 ≤ c.depth ∧ c.depth ≤ 96 := by
  cases c <;> decide

structure Nested (r : KernelRun) (k l : Nat) (root : Word) (c : Caller) : Prop where
  enter : Entering r l root 0x203f10 c.back 23
  map : Direct.Mapped r l root
  flow : Flow r k l (StackPart (reg (stage r k) 4))
  sp : reg (stage r l) 4 = reg (stage r k) 4 - num c.depth
  proc : reg (stage r l) 7 = reg (stage r k) 7
  src : reg (stage r l) 6 = reg (stage r k) 6
  buf : reg (stage r l) 2 = 0x629300

set_option maxRecDepth 1500
set_option maxHeartbeats 220000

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

variable {ans : Word}

structure Complete (r : KernelRun) (k l : Nat) (root ret ans : Word) (e : Edit)
    (P : Word → Prop) : Prop where
  dest : Reached r l root ret
  ptr : reg (stage r l) 4 = reg (stage r k) 4 + 8
  value : reg (stage r l) 0 = ans
  flow : Flow r k l P
  preserved : Preserved r k l e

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

set_option maxHeartbeats 140000

def pathA : Word := 0x629300
def leafA : Word := 0x629400

structure Piece (m : Ram) (start : Nat) (xs : Bytes) : Prop where
  fits : start + xs.length < 256
  data : ∀ j < xs.length, atByte m pathA (start+j) = keyByte xs j
  nonzero : ∀ j < xs.length, keyByte xs j ≠ 0
  ordinary : ∀ j < xs.length, keyByte xs j ≠ 0x2f
  stop : atByte m pathA (start+xs.length) = 0 ∨ atByte m pathA (start+xs.length) = 0x2f

def leafWrites (x : Word) := RangeMask leafA 61 x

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

def LeafPrefix (m : Ram) (xs : Bytes) (i : Nat) :=
  ∀ j < i, atByte m leafA j = keyByte xs j

private theorem LeafPrefix.store (p : LeafPrefix m xs i) (h : i ≤ 60) :
    LeafPrefix (memStore m (leafA + num i) (keyByte xs i)) xs (i+1) := by
  intro j hj
  by_cases e : i = j
  · subst j; exact memLoad_memStore_8 _ _ _
  have := locLeaf h
  have := locLeaf (i := j) (by omega)
  unfold atByte
  rw [apart _ (by omega) (by omega) (by omega)]
  exact p j (by omega)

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

structure PartRegs (s : View) (start i : Nat) : Prop where
  buf : s.g 12 = pathA
  leaf : s.g 3 = leafA
  index : s.g 13 = num (start+i)
  count : s.g 1 = num i

def SavedPart (s t : View) :=
  t.g 4 = s.g 4 ∧ t.g 5 = s.g 5 ∧ t.g 8 = s.g 8 ∧ t.g 14 = s.g 14 ∧ t.g 15 = s.g 15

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

private theorem partEnd (pc : s.pc = 0x204030) (d : Data s.ram)
    (a : PartRegs s start i) (short : i ≤ 60) :
    ∃ t, Steps leafWrites s t ∧ t.pc = 0x204038 ∧
      t.ram = memStore s.ram (leafA + num i) (0#8) ∧
      PartRegs t start i ∧ SavedPart s t := by
  have z := Steps.refl leafWrites s
  have b := z.next i204030 pc trivial
  have c := b.next i204032 rfl trivial
  let eax := ((s.g 1).setWidth 32).setWidth 64
  have addr : s.g 3 + (((eax.setWidth 32).setWidth 64) <<< 0) + 0 = leafA + num i := by
    unfold eax
    rw [a.leaf,a.count,trimIndex (by omega),trimIndex (by omega)]; simp
  have e := c.next i204034 rfl (by
    change WritableBytes _ (s.g 3 + (((eax.setWidth 32).setWidth 64) <<< 0) + 0) 1 _
    rw [addr]
    refine leafWritable ?_ short
    exact d)
  refine ⟨_,e,rfl,?_,⟨a.buf,a.leaf,a.index,a.count⟩,rfl,rfl,rfl,rfl,rfl⟩
  change memStore s.ram (s.g 3 + (((eax.setWidth 32).setWidth 64) <<< 0) + 0) _ = _
  rw [addr]

private theorem partLoop (pc : s.pc = 0x203ff0) (d : Data s.ram)
    (a : PartRegs s start i) (p : Piece s.ram start xs)
    (written : LeafPrefix s.ram xs i) (short : xs.length ≤ 60)
    (left : Nat) (total : i + left = xs.length) :
    ∃ t, Steps leafWrites s t ∧ t.pc = 0x204038 ∧ PartRegs t start xs.length ∧
      SavedPart s t ∧ HoldsName t.ram leafA xs ∧ Terminated t.ram leafA xs.length := by
  induction left generalizing i s with
  | zero =>
    rw [Nat.add_zero] at total
    subst i
    obtain ⟨v,z,mem,g,_,ans⟩ := partRead pc d a p.fits
    have h : v.pc = 0x204030 := by
      rcases ans with ⟨h,_⟩|⟨_,e,f⟩
      · exact h
      exact False.elim (p.stop.elim e f)
    have regs : PartRegs v start xs.length :=
      ⟨(g 12 (by decide)).trans a.buf,(g 3 (by decide)).trans a.leaf,
        (g 13 (by decide)).trans a.index,(g 1 (by decide)).trans a.count⟩
    obtain ⟨t,y,q,m,b,save⟩ := partEnd h (mem.symm ▸ d) regs short
    have hold : HoldsName t.ram leafA xs := by
      rw [m,mem,show 0#8 = keyByte xs xs.length from (keyEnd xs).symm]
      exact fun j l => written.store short j (by omega)
    refine ⟨_,z.trans y,q,b,?_,hold,short,?_,?_⟩
    · exact ⟨save.1.trans (g 4 (by decide)),save.2.1.trans (g 5 (by decide)),
        save.2.2.1.trans (g 8 (by decide)),save.2.2.2.1.trans (g 14 (by decide)),
        save.2.2.2.2.trans (g 15 (by decide))⟩
    · intro j l
      rw [hold j (by omega)]; exact p.nonzero _ l
    · rw [hold _ (Nat.le_refl _),keyEnd]
  | succ left ih =>
    have fit := p.fits
    have lt : i < xs.length := by omega
    obtain ⟨v,z,mem,g,ch,ans⟩ := partRead pc d a (by omega)
    have b := p.data i lt
    rw [b] at ans ch
    have h : v.pc = 0x203ffe := by
      rcases ans with ⟨_,e⟩|⟨h,_⟩
      · exact False.elim (e.elim (p.nonzero _ lt) (p.ordinary _ lt))
      exact h
    have regs : PartRegs v start i :=
      ⟨(g 12 (by decide)).trans a.buf,(g 3 (by decide)).trans a.leaf,
        (g 13 (by decide)).trans a.index,(g 1 (by decide)).trans a.count⟩
    obtain ⟨t,y,q,m,next,st⟩ := partAdvance h (mem.symm ▸ d) regs (by omega) (by omega)
    rw [mem,ch] at m
    have d' : Data t.ram := by rw [m]; exact d.store
    have p' : Piece t.ram start xs := by rw [m]; exact p.store (by omega) _
    have wr : LeafPrefix t.ram xs (i+1) := by rw [m]; exact written.store (by omega)
    obtain ⟨u,f,pc',a',save,out,term⟩ := ih q d' next p' wr (by omega)
    refine ⟨u,(z.trans y).trans f,pc',a',?_,out,term⟩
    exact ⟨save.1.trans (st.1.trans (g 4 (by decide))),save.2.1.trans (st.2.1.trans (g 5 (by decide))),
      save.2.2.1.trans (st.2.2.1.trans (g 8 (by decide))),
      save.2.2.2.1.trans (st.2.2.2.1.trans (g 14 (by decide))),
      save.2.2.2.2.trans (st.2.2.2.2.trans (g 15 (by decide)))⟩

theorem extract_component (pc : s.pc = 0x203ff0) (d : Data s.ram)
    (a : PartRegs s start 0) (p : Piece s.ram start xs) (short : xs.length ≤ 60) :
    ∃ t, Steps leafWrites s t ∧ t.pc = 0x204038 ∧ PartRegs t start xs.length ∧
      SavedPart s t ∧ HoldsName t.ram leafA xs ∧ Terminated t.ram leafA xs.length :=
  partLoop pc d a p (fun _ h => False.elim (Nat.not_lt_zero _ h)) short xs.length (Nat.zero_add _)

theorem piece_of_path {pre post : Bytes}
    (path : HoldsName m pathA (pre ++ xs ++ post))
    (len : (pre ++ xs ++ post).length < 256)
    (nz : ∀ j < (pre ++ xs ++ post).length, keyByte (pre ++ xs ++ post) j ≠ 0)
    (inside : ∀ j < xs.length, keyByte xs j ≠ 0x2f)
    (endAt : post = [] ∨ ∃ ys, post = 0x2f :: ys) :
    Piece m pre.length xs := by
  simp only [List.length_append] at len nz
  have key (j : Nat) (hj : j < xs.length) :
      keyByte (pre ++ xs ++ post) (pre.length+j) = keyByte xs j := by
    unfold keyByte
    rw [List.getElem?_append_left (by simp only [List.length_append]; omega),
      List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  refine ⟨by omega,fun j hj => (path _ (by simp only [List.length_append]; omega)).trans (key j hj),
    fun j hj => ?_,inside,?_⟩
  · rw [← key j hj]
    exact nz _ (by omega)
  · rw [path _ (by simp only [List.length_append]; omega),← List.length_append]
    rcases endAt with e | ⟨ys,e⟩
    · rw [e,List.append_nil,keyEnd]; exact .inl rfl
    · right
      rw [e]
      unfold keyByte
      rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
      rfl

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

def target32 : Option Nat → Dword
  | none => 0xffffffff
  | some i => BitVec.ofNat 32 i

private theorem active32 (h : i < 256) : BitVec.ofNat 32 i ≠ 0xffffffff#32 := by
  intro e
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at this
  change i = 4294967295 at this
  omega

theorem exec_fields {bp out : Word} {tgt : Option Nat}
    (d : Data m) (bound : ∀ j, tgt = some j → j < 256)
    (target : LowArea m (bp + 0xffffffffffffffec) 4) (idx : execTarget m bp = target32 tgt)
    (dest : LowArea m out 4) (outside : 0x629300 ≤ out.toNat) (who : Fin 16) :
    ExecAreas m bp (Roles.procAddr who) out 0 := by
  refine ⟨fun _ => target,?_,?_,procField d who (n := 0x2bc) (by decide),dest,outside⟩
  · intro _ ne
    rw [idx] at ne ⊢
    cases tgt with
    | none => exact False.elim (ne rfl)
    | some j =>
      have h := bound j rfl
      have := baseNat h
      have : (base j + 16).toNat = (base j).toNat + 16 := displaced (base j) 16 (by omega)
      rw [show inodeOffset (target32 (some j)) + 0x222af0 = base j + 16 from fieldEq h 16]
      exact Live.area d (by decide) (by decide) (by omega) (by omega)
  · intro _ ne
    rw [idx] at ne ⊢
    cases tgt with
    | none => exact False.elim (ne rfl)
    | some j =>
      have h := bound j rfl
      have := baseNat h
      have : (base j + 20).toNat = (base j).toNat + 20 := displaced (base j) 20 (by omega)
      rw [show inodeOffset (target32 (some j)) + 0x222af4 = base j + 20 from fieldEq h 20]
      exact Live.area d (by decide) (by decide) (by omega) (by omega)

theorem exec_verdict {bp out : Word} {tgt : Option Nat} (who : Fin 16)
    (bound : ∀ j, tgt = some j → j < 256) (idx : execTarget m bp = target32 tgt)
    (dir : Nat) (leaf : Bytes) :
    execVerdict m bp (Roles.procAddr who) 0 = (execResult m who out (.ok dir tgt leaf)).1 := by
  cases tgt with
  | none =>
    unfold execVerdict
    rw [idx,ite_eq_right (by decide),ite_eq_left (by rfl)]
    rfl
  | some j =>
    have h := bound j rfl
    have md : execMode m (target32 (some j)) = mode m j :=
      congrArg (fun a => memLoad m a 32) (fieldEq h 16)
    have ow : memLoad m (inodeOffset (target32 (some j)) + 0x222af4) 32 = owner m j :=
      congrArg (fun a => memLoad m a 32) (fieldEq h 20)
    unfold execVerdict
    rw [idx,ite_eq_right (by decide),ite_eq_right (show target32 (some j) ≠ 0xffffffff#32 from active32 h),md,ow]
    by_cases reg : 0xf000#32 &&& mode m j = 0x8000#32
    · simp [execResult,executable,reg,uid]
      split <;> rfl
    · simp [execResult,executable,reg]

theorem getcwd_unlinked (o : Ordinary r) (h : Reached r k root 0x204e80)
    (map : Direct.Mapped r k root) (proc : reg (stage r k) 7 = Roles.procAddr who)
    (cell : Contains (r.state k).cpu.external (reg (stage r k) 4) ret) (low : ret.toNat < 2^32)
    (d : Data (r.state k).cpu.external) (enabled : hasFs (r.state k).cpu.external who)
    (bound : cwd (r.state k).cpu.external who < 256)
    (gone : links (r.state k).cpu.external (cwd (r.state k).cpu.external who) = 0) :
    Reached r (k+8) root ret ∧ reg (stage r (k+8)) 0 = enoent ∧
      reg (stage r (k+8)) 4 = reg (stage r k) 4 + 8 ∧
      Flow r k (k+8) (fun _ => False) ∧ Preserved r k (k+8) .none := by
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
  have eq : memLoad m (inodeOffset x + 0x222afc) 32 = 0#32 := by rw [addr]; exact gone
  have z := beginSegment (fun _ => False) h map
  have a := z.next o i204e80 rfl (areaRead flag rfl)
  have b := a.next o i204e87 rfl rfl
  have c := b.next o i204e8d (nextByNe on) (areaRead loc rfl)
  have f := c.next o i204e93 rfl trivial
  have g := f.next o i204e9a rfl (areaRead live rfl)
  have j := g.next o i204ea1 rfl rfl
  have q := j.next o i204f9e (nextByEq eq) trivial
  have e := q.next o i204fa5 rfl ⟨cell.toCell,by
    change (memLoad m (reg (stage r k) 4) 64).toNat < 2^32
    rw [show memLoad m (reg (stage r k) 4) 64 = ret from cell.value]; exact low⟩
  refine ⟨e.dest cell.value,e.model.regs 0,e.model.regs 4,e.flow,?_⟩
  exact preserve (sp := reg (stage r k) 4) (B := fun _ => False)
    (e.flow.allow fun _ h => False.elim h)

set_option maxHeartbeats 185000
theorem exec_through_ret (o : Ordinary r) (h : Reached r k root 0x205039)
    (map : Direct.Mapped r k root) (w : Window (r.state k).cpu.external sp)
    (ptr : reg (stage r k) 4 = sp - num 48 + 8)
    (cell : Contains (r.state k).cpu.external sp ret) (low : ret.toNat < 2^32)
    (areas : ExecAreas (r.state k).cpu.external (reg (stage r k) 5) (reg (stage r k) 14)
      (reg (stage r k) 3) (reg (stage r k) 0))
    (sep : sp.toNat + 8 ≤ (reg (stage r k) 3).toNat ∨
      (reg (stage r k) 3).toNat + 4 ≤ sp.toNat - 40) :
    let m := (r.state k).cpu.external
    let bp := reg (stage r k) 5
    let out := reg (stage r k) 3
    let rv := execVerdict m bp (reg (stage r k) 14) (reg (stage r k) 0)
    ∃ l, Reached r l root ret ∧ reg (stage r l) 4 = sp + 8 ∧ reg (stage r l) 0 = rv ∧
      (rv = 0 → memLoad (r.state l).cpu.external out 32 = execTarget m bp) ∧
      Flow r k l (fun x => rv = 0 ∧ RangeMask out 4 x) ∧ Preserved r k l .none := by
  obtain ⟨j,ep,ax,rsp,copied,fl,_⟩ := exec_decision o h map areas
  have hi := w.hi
  have bound := areas.output.2
  have mp := fl.mapped map (by
    intro x hit touch
    have low : 0x1a00000 ≤ x.toNat := hit.1
    have := touch.2.2
    omega)
  have val : memLoad (r.state j).cpu.external sp 64 = ret := by
    refine (flowMemLoadEq fl sp 64 cell.hi ?_).trans cell.value
    intro j hj bad
    have := Pipes.small_add (a := sp) (i := j) (by omega)
    have := bad.2
    unfold RangeMask at this
    omega
  obtain ⟨l,retPC,finalSp,rv,last⟩ := outerRet .exec o ep mp (w.move fl) (rsp.trans ptr) val low
  have all := fl.trans (last.allow fun _ h => False.elim h)
  refine ⟨l,retPC,finalSp,rv.trans ax,?_,all,?_⟩
  · intro ok
    exact (flowMemLoadEq last (reg (stage r k) 3) 32 bound (fun _ _ => id)).trans (copied ok)
  · apply preserve (sp := sp) (B := RangeMask (reg (stage r k) 3) 4)
    exact all.allow (fun _ t => .inr (.inl ⟨Nat.le_trans areas.outside t.2.1,t.2⟩))

theorem chmod_through_ret (o : Ordinary r) (h : Reached r k root 0x20436c)
    (map : Direct.Mapped r k root) (w : Window (r.state k).cpu.external sp)
    (ptr : reg (stage r k) 4 = sp - num 48 + 8)
    (cell : Contains (r.state k).cpu.external sp ret) (low : ret.toNat < 2^32)
    (own : LowArea (r.state k).cpu.external (inodeUid r k) 4)
    (usr : LowArea (r.state k).cpu.external (callerUid r k) 4)
    (i : Fin 256) (addr : (modeAddr r k).toNat = nodeBase i + 16)
    (field : LowArea (r.state k).cpu.external (modeAddr r k) 4) :
    let mem := (r.state k).cpu.external
    let allowed := memLoad mem (inodeUid r k) 32 = memLoad mem (callerUid r k) 32
    ∃ l, Reached r l root ret ∧ reg (stage r l) 4 = sp + 8 ∧
      reg (stage r l) 0 = (if allowed then 0 else eperm) ∧
      (allowed → memLoad (r.state l).cpu.external (modeAddr r k) 32 =
        chmodBits (memLoad mem (modeAddr r k) 32) (lo (stage r k) 14)) ∧
      Flow r k l (fun x => allowed ∧ Edit.contains (.mode i) x) ∧ Preserved r k l (.mode i) := by
  let allowed := memLoad (r.state k).cpu.external (inodeUid r k) 32 =
    memLoad (r.state k).cpu.external (callerUid r k) 32
  let mask := fun x => allowed ∧ Edit.contains (.mode i) x
  have sep (x : Word) (hx : TableBytes c6iMetalLayout x) (hit : mask x) : False := by
    have a : 0x1a00000 ≤ x.toNat := hx.1
    have b := editBounds hit.2
    omega
  have frame {u : Nat} (f : Flow r k u mask) : Preserved r k u (.mode i) := by
    exact preserve (sp := sp) (B := pathBuffers) (f.allow (fun _ h => .inr (.inr h.2)))
  let z := beginSegment (fun _ => False) h map
  have b := z.next o i20436c rfl (areaRead own rfl)
  have c := b.next o i204372 rfl trivial
  have d := c.next o i204379 rfl (areaRead usr rfl)
  have e := d.next o i20437f rfl rfl
  obtain ⟨ep,ax,cx,r14,fl⟩ := chmod_owner o h map own usr
  have rsp : reg (stage r (k+4)) 4 = sp - num 48 + 8 := (e.model.regs 4).trans ptr
  by_cases yes : allowed
  case neg =>
    rw [ite_eq_right yes] at ep
    have prior := fl.allow (Q := mask) (fun _ h => False.elim h)
    have top := (flowMemLoadEq fl sp 64 cell.hi (fun _ _ => id)).trans cell.value
    obtain ⟨l,pc,st,rv,f⟩ := outerRet .chmod o ep e.map (w.move fl) rsp top low
    have all := prior.trans (f.allow (fun _ h => False.elim h))
    exact ⟨_,pc,st,(rv.trans ax).trans (ite_eq_right yes).symm,
      fun h => False.elim (yes h),all,frame all⟩
  rw [ite_eq_left yes] at ep
  have eq : modeAddr r (k+4) = modeAddr r k := by unfold modeAddr; rw [cx]
  have wr : LowArea (r.state (k+4)).cpu.external (modeAddr r (k+4)) 4 := by
    rw [eq]
    refine ⟨⟨field.1.lo,field.1.hi,?_⟩,field.2⟩
    intro j hj
    have := field.2
    exact fl.live _ (.inl (by rw [field.1.addr hj]; omega)) (field.1.live j hj)
  obtain ⟨ep',zero,val,f,_⟩ := chmod_write o ep e.map i (by rw [eq,addr]) wr
  have p1 := (beginSegment (Edit.contains (.mode i)) ep e.map).next o i204381 rfl trivial
  have p2 := p1.next o i204386 rfl (areaRead wr rfl)
  have p3 := p2.next o i20438c rfl trivial
  have p4 := p3.next o i204393 rfl trivial
  have p5 := p4.next o i204396 rfl (areaWrite wr rfl (by
    intro j hj
    change Edit.contains (.mode i) (modeAddr r (k+4) + BitVec.ofNat 64 j)
    simp only [Edit.contains]
    rw [wr.1.addr hj,eq,addr]
    omega))
  have p6 := p5.next o i20439d rfl trivial
  have p7 := p6.next o i20439f rfl trivial
  have fl' : Flow r k (k+4+7) mask :=
    (fl.allow (fun _ h => False.elim h)).trans (f.allow (fun _ h => ⟨yes,h⟩))
  have top : memLoad (r.state (k+4+7)).cpu.external sp 64 = ret := by
    refine (flowMemLoadEq fl' sp 64 cell.hi ?_).trans cell.value
    intro j hj hit
    have := cell.lo
    have := cell.hi
    have := Pipes.small_add (a := sp) (i := j) (by omega)
    have := editBounds hit.2
    omega
  obtain ⟨l,pc,st,rv,last⟩ := outerRet .chmod o ep' (fl'.mapped map sep) (w.move fl')
    ((p7.model.regs 4).trans rsp) top low
  have all := fl'.trans (last.allow fun _ h => False.elim h)
  refine ⟨l,pc,st,(rv.trans zero).trans (ite_eq_left yes).symm,?_,all,frame all⟩
  intro _
  unfold lo at val
  rw [eq,r14,flowMemLoadEq fl (modeAddr r k) 32 field.2 (fun _ _ => id)] at val
  exact (flowMemLoadEq last (modeAddr r k) 32 field.2 (fun _ _ => id)).trans val

def Caller.last : Caller → Site
  | .exec => i205034
  | .stat => i20427d
  | .chmod => i20433d
  | .mkdir => i204623

def LookupWrites (sp : Word) (x : Word) :=
  ScanWrites sp x ∨ (sp.toNat + 48 ≤ x.toNat ∧ x.toNat < sp.toNat + 56)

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

variable {d : Dword} {off : Word} {best : Option Nat}

private theorem atMost (a b : Word) :
    condHolds 6 (cmpSpec a b) = decide (a.toNat ≤ b.toNat) := by
  rw [condHolds_6,cmpSpec_ZF,Refine.cmpSpec_CF,Bool.eq_iff_iff]
  simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  exact ⟨fun z => z.elim Nat.le_of_lt (fun e => e ▸ Nat.le_refl _),
    fun z => (Nat.lt_or_eq_of_le z).imp_right BitVec.eq_of_toNat_eq⟩

private theorem minimumSkip (a : Minimum m d off 1 i best) (no : ¬Eligible m d off i) :
    Minimum m d off 1 (i+1) best := by
  cases best with
  | none =>
    intro j lo hi
    by_cases e : j = i
    · exact e.symm ▸ no
    exact a _ lo (by omega)
  | some b =>
    obtain ⟨lo,lt,yes,prior⟩ := a
    refine ⟨lo,by omega,yes,?_⟩
    intro j lo hi ok
    by_cases e : j = i
    · exact False.elim (no (e ▸ ok))
    exact prior _ lo (by omega) ok

private theorem minimumChoose (a : Minimum m d off 1 i best) (lo : 1 ≤ i)
    (ok : Eligible m d off i)
    (wins : ∀ b, best = some b → (ino m i).toNat < (ino m b).toNat) :
    Minimum m d off 1 (i+1) (some i) := by
  refine ⟨lo,Nat.lt_succ_self _,ok,?_⟩
  intro j lj hj okj
  by_cases e : i = j
  · subst j; exact .inr ⟨rfl,Nat.le_refl _⟩
  cases best with
  | none => exact False.elim (a _ lj (by omega) okj)
  | some b =>
    have prev := a.2.2.2 j lj (by omega) okj
    have lt := wins _ rfl
    rcases prev with p|⟨p,_⟩
    · exact .inl (Nat.lt_trans lt p)
    exact .inl (Nat.lt_of_lt_of_eq lt (congrArg BitVec.toNat p))

private theorem minimumStay {b : Nat} (a : Minimum m d off 1 i (some b))
    (le : (ino m b).toNat ≤ (ino m i).toNat) : Minimum m d off 1 (i+1) (some b) := by
  obtain ⟨lo,lt,yes,prior⟩ := a
  refine ⟨lo,by omega,yes,?_⟩
  intro j lj hj ok
  by_cases e : j = i
  · subst j
    exact (Nat.lt_or_eq_of_le le).imp_right fun eq => ⟨BitVec.eq_of_toNat_eq eq,by omega⟩
  exact prior _ lj (by omega) ok

private theorem minimumUnique {a b : Option Nat}
    (x : Minimum m d off 1 256 a) (y : Minimum m d off 1 256 b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some j => exact False.elim (x _ y.1 y.2.1 y.2.2.1)
  | some i =>
    cases b with
    | none => exact False.elim (y _ x.1 x.2.1 x.2.2.1)
    | some j =>
      have h := x.2.2.2 j y.1 y.2.1 y.2.2.1
      have g := y.2.2.2 i x.1 x.2.1 x.2.2.1
      unfold Precedes at h g
      apply congrArg some
      rcases h with h|⟨h,le⟩ <;> rcases g with g|⟨g,ge⟩
      · omega
      · have := congrArg BitVec.toNat g; omega
      · have := congrArg BitVec.toNat h; omega
      · omega

private theorem dentFilter (pc : s.pc = 0x20449a) (data : Data s.ram)
    (lt : i < 256) (addr : s.g 0 + 0x4292e0 = base i) :
    ∃ t, Steps (fun _ => False) s t ∧ t.ram = s.ram ∧
      (∀ j, j ≠ 2 → t.g j = s.g j) ∧ t.g 2 = ino s.ram i ∧
      ((t.pc = 0x204490 ∧ ¬Eligible s.ram ((s.g 14).setWidth 32) (s.g 12) i) ∨
       (t.pc = 0x2044bd ∧ Eligible s.ram ((s.g 14).setWidth 32) (s.g 12) i)) := by
  have hn := baseNat lt
  have lk : s.g 0 + 0x4292fc = base i + 28 := by rw [← addr,BitVec.add_assoc]; rfl
  have pa : s.g 0 + 0x4292f8 = base i + 24 := by rw [← addr,BitVec.add_assoc]; rfl
  have hl : (base i + 28).toNat = (base i).toNat + 28 := displaced _ 28 (by omega)
  have hp : (base i + 24).toNat = (base i).toNat + 24 := displaced _ 24 (by omega)
  let x := memLoad s.ram (s.g 0 + 0x4292e0) 64
  have val : x = ino s.ram i := by unfold x; rw [addr]; rfl
  have keep (j : Gpr) (ne : j ≠ 2) : put s.g 2 x j = s.g j := ite_eq_right ne
  have z := Steps.refl (fun _ => False) s
  have a := z.next i20449a pc (by
    change Readable s (s.g 0 + 0x4292e0) 8
    rw [addr]
    exact data.rd rfl (by omega) (by omega))
  have b := a.next i2044a1 rfl trivial
  have c := b.next i2044a4 rfl rfl
  have test : (if ((x &&& x) == 0) then 0x204490#64 else 0x2044a6) =
      if ino s.ram i = 0 then 0x204490 else 0x2044a6 := by
    rw [BitVec.and_self,val]; simp
  by_cases missing : ino s.ram i = 0
  · exact ⟨_,c,rfl,keep,val,.inl ⟨test.trans (ite_eq_left missing),fun h => h.1.1 missing⟩⟩
  have f := c.next i2044a6 (test.trans (ite_eq_right missing)) (by
    change Readable _ (s.g 0 + 0x4292fc) 4
    rw [lk]
    exact data.rd rfl (by omega) (by omega))
  have g := f.next i2044ad rfl rfl
  have link : (if condHolds 4 (cmpSpec (memLoad s.ram (s.g 0 + 0x4292fc) 32) 0#32)
      then 0x204490#64 else 0x2044af) = if links s.ram i = 0 then 0x204490 else 0x2044af := by
    rw [lk,condHolds_4,cmpSpec_ZF]; simp [links] <;> rfl
  by_cases gone : links s.ram i = 0
  · exact ⟨_,g,rfl,keep,val,.inl ⟨link.trans (ite_eq_left gone),fun h => h.1.2.1 gone⟩⟩
  have e := g.next i2044af (link.trans (ite_eq_right gone)) (by
    change Readable _ (s.g 0 + 0x4292f8) 4
    rw [pa]
    exact data.rd rfl (by omega) (by omega))
  have y := e.next i2044b6 rfl rfl
  have par : (if !condHolds 4 (cmpSpec (memLoad s.ram (s.g 0 + 0x4292f8) 32)
      ((s.g 14).setWidth 32)) then 0x204490#64 else 0x2044b8) =
      if parent s.ram i = (s.g 14).setWidth 32 then 0x2044b8 else 0x204490 := by
    rw [pa,condHolds_4,cmpSpec_ZF]; simp [parent] <;> rfl
  by_cases dir : parent s.ram i = (s.g 14).setWidth 32
  case neg => exact ⟨_,y,rfl,keep,val,.inl ⟨par.trans (ite_eq_right dir),fun h => dir h.1.2.2⟩⟩
  have v := y.next i2044b8 (par.trans (ite_eq_left dir)) trivial
  have u := v.next i2044bb rfl rfl
  have pos : (if condHolds 6 (cmpSpec x (s.g 12)) then 0x204490#64 else 0x2044bd) =
      if (ino s.ram i).toNat ≤ (s.g 12).toNat then 0x204490 else 0x2044bd := by
    rw [val,atMost]; simp
  refine ⟨_,u,rfl,keep,val,?_⟩
  by_cases old : (ino s.ram i).toNat ≤ (s.g 12).toNat
  · exact .inl ⟨pos.trans (ite_eq_left old),fun h => Nat.not_lt_of_ge old h.2⟩
  · exact .inr ⟨pos.trans (ite_eq_right old),⟨missing,gone,dir⟩,Nat.lt_of_not_ge old⟩

private theorem narrowIndex (h : i < 256) : (num i).setWidth 32 = BitVec.ofNat 32 i := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,num_small (by omega),BitVec.toNat_ofNat]

private theorem dentBetter (pc : s.pc = 0x2044bd) (data : Data s.ram)
    (id : s.g 2 = ino s.ram i) (hold : s.g 15 = slotWord best)
    (before : Minimum s.ram d off 1 i best) (lt : i < 256) :
    ∃ t, Steps (fun _ => False) s t ∧ t.ram = s.ram ∧
      (∀ j, j ≠ 6 → t.g j = s.g j) ∧
      ((t.pc = 0x20447f ∧ ∀ b, best = some b →
        (ino s.ram i).toNat < (ino s.ram b).toNat) ∨
       (t.pc = 0x204490 ∧ Minimum s.ram d off 1 (i+1) best)) := by
  have z := Steps.refl (fun _ => False) s
  have a := z.next i2044bd pc trivial
  have b := a.next i2044c1 rfl rfl
  cases best with
  | none =>
    have nil : (s.g 15).setWidth 32 = 0xffffffff#32 := by rw [hold]; rfl
    exact ⟨_,b,rfl,fun _ _ => rfl,.inl ⟨nextByEq nil,by intro j hj; contradiction⟩⟩
  | some j =>
    have lim := before.2.1
    have bound : j < 256 := by omega
    have pos : (s.g 15).setWidth 32 = BitVec.ofNat 32 j := by rw [hold]; exact narrowIndex bound
    have ne : (s.g 15).setWidth 32 ≠ 0xffffffff#32 := by rw [pos]; exact active32 bound
    have addr : inodeOffset ((s.g 15).setWidth 32) + 0x222ae0 = base j := by
      rw [pos]
      exact slotAddr bound (slotWord32 bound)
    have hn := baseNat bound
    have e := b.next i2044c3 (nextByNe ne) trivial
    have f := e.next i2044c6 rfl trivial
    have g := f.next i2044cd rfl (by
      change Readable _ (inodeOffset ((s.g 15).setWidth 32) + 0x222ae0) 8
      rw [addr]
      exact data.rd rfl (by omega) (by omega))
    have y := g.next i2044d4 rfl rfl
    have keep (k : Gpr) (ne : k ≠ 6) :
        put (put s.g 6 (((s.g 15).setWidth 32).setWidth 64)) 6
        (inodeOffset ((s.g 15).setWidth 32)) k = s.g k := by
      rw [put,ite_eq_right ne,put,ite_eq_right ne]
    have branch : (if condHolds 2 (cmpSpec (s.g 2)
        (memLoad s.ram (inodeOffset ((s.g 15).setWidth 32) + 0x222ae0) 64))
        then 0x20447f#64 else 0x2044d6) =
        if (ino s.ram i).toNat < (ino s.ram j).toNat then 0x20447f else 0x2044d6 := by
      have cond (x y : Word) : condHolds 2 (cmpSpec x y) = decide (x.toNat < y.toNat) := rfl
      rw [addr,id,cond]
      by_cases h : (ino s.ram i).toNat < (ino s.ram j).toNat
      · rw [ite_eq_left h]; exact ite_eq_left (decide_eq_true h)
      · rw [ite_eq_right h]; exact ite_eq_right (mt of_decide_eq_true h)
    by_cases smaller : (ino s.ram i).toNat < (ino s.ram j).toNat
    · refine ⟨_,y,rfl,keep,.inl ⟨branch.trans (ite_eq_left smaller),?_⟩⟩
      intro b eq
      cases eq
      exact smaller
    have u := y.next i2044d6 (branch.trans (ite_eq_right smaller)) trivial
    exact ⟨_,u,rfl,keep,.inr ⟨rfl,minimumStay before (Nat.le_of_not_gt smaller)⟩⟩

private theorem dentSelect (pc : s.pc = 0x20449a) (data : Data s.ram)
    (lo : 1 ≤ i) (lt : i < 256) (addr : s.g 0 + 0x4292e0 = base i)
    (idx : s.g 1 = num i) (hold : s.g 15 = slotWord best)
    (before : Minimum s.ram ((s.g 14).setWidth 32) (s.g 12) 1 i best) :
    ∃ t best', Steps (fun _ => False) s t ∧ t.pc = 0x204490 ∧ t.ram = s.ram ∧
      (∀ j, j ≠ 2 → j ≠ 6 → j ≠ 15 → t.g j = s.g j) ∧ t.g 15 = slotWord best' ∧
      Minimum s.ram ((s.g 14).setWidth 32) (s.g 12) 1 (i+1) best' := by
  obtain ⟨v,z,mem,regs,id,branch⟩ := dentFilter pc data lt addr
  rcases branch with ⟨q,no⟩|⟨q,ok⟩
  · exact ⟨v,best,z,q,mem,fun j n _ _ => regs j n,(regs 15 (by decide)).trans hold,
      minimumSkip before no⟩
  have a : Minimum v.ram ((s.g 14).setWidth 32) (s.g 12) 1 i best := by rw [mem]; exact before
  obtain ⟨t,f,em,g,result⟩ := dentBetter q (mem.symm ▸ data) (by rw [mem,id])
    ((regs 15 (by decide)).trans hold) a lt
  rw [mem] at result
  have keep (j : Gpr) (a : j ≠ 2) (b : j ≠ 6) : t.g j = s.g j := (g j b).trans (regs j a)
  rcases result with ⟨p,win⟩|⟨p,stay⟩
  · have y := f.next i20447f p trivial
    have x := y.next i204482 rfl trivial
    refine ⟨_,some i,z.trans x,rfl,em.trans mem,?_,?_,minimumChoose before lo ok win⟩
    · intro j n b c
      exact (ite_eq_right c).trans (keep j n b)
    · change ((t.g 1).setWidth 32).setWidth 64 = num i
      rw [keep 1 (by decide) (by decide),idx,trimIndex lt]
  · exact ⟨_,best,z.trans f,p,em.trans mem,fun j a b _ => keep j a b,
      (keep 15 (by decide) (by decide)).trans hold,stay⟩

private theorem incSlot (lt : i < 256) :
    ((num i).setWidth 32 + 1).setWidth 64 = num (i+1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_add,BitVec.toNat_setWidth,
    num_small (by omega),num_small (by omega)]
  change (i % 2^32 + 1) % 2^32 % 2^64 = i+1
  omega

set_option maxRecDepth 16384

set_option maxHeartbeats 400000 in
private theorem dentAdvance (pc : s.pc = 0x204490)
    (lt : i < 256) (addr : s.g 0 + 0x4292e0 = base i) (idx : s.g 1 = num i) :
    ∃ t, Steps (fun _ => False) s t ∧ t.ram = s.ram ∧
      (∀ j, j ≠ 0 → j ≠ 1 → t.g j = s.g j) ∧ t.g 0 + 0x4292e0 = base (i+1) ∧
      t.g 1 = num (i+1) ∧
      ((t.pc = 0x2044e0 ∧ i+1 = 256) ∨ (t.pc = 0x20449a ∧ i+1 < 256)) := by
  have step : base i + 0x2068 = base (i+1) := by
    unfold base
    change num _ + num 0x2068 = num _
    rw [num_add,show 0x222ae0 + i * 0x2068 + 0x2068 = 0x222ae0 + (i+1)*0x2068 by omega]
  let v := i204490.step s
  have first : v.g 0 = s.g 0 := rfl
  have eq : v.g 0 + 0x2068#64 + 0x4292e0 = base (i+1) := by
    rw [first,← step,← addr,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have z := Steps.refl (fun _ => False) s
  have a := z.next i204490 pc trivial
  have b := a.next i204492 rfl trivial
  have c := b.next i204498 rfl rfl
  refine ⟨_,c,by kernel_rfl,?_,?_,?_,?_⟩
  · intro j h g
    change put (put s.g 1 _) 0 _ j = _
    rw [put,ite_eq_right h,put,ite_eq_right g]
  · exact eq
  · change ((s.g 1).setWidth 32 + 1).setWidth 64 = _
    rw [idx,incSlot lt]
  · have branch : (i204498.step (i204492.step v)).pc =
        (if (v.g 0 + 0x2068#64 == 0) then (0x2044e0 : Word) else 0x20449a) := by kernel_rfl
    rw [branch]
    by_cases last : i+1 = 256
    · rw [last,show base 256 = 0x4292e0 by decide] at eq
      have zero := congrArg (fun a : Word => a - 0x4292e0) eq
      change v.g 0 + 0x2068#64 + 0x4292e0 - 0x4292e0 = (0x4292e0 : Word) - 0x4292e0 at zero
      rw [BitVec.add_sub_cancel,BitVec.sub_self] at zero
      rw [zero]; exact .inl ⟨rfl,last⟩
    · have bound : i+1 < 256 := by omega
      have ne : v.g 0 + 0x2068#64 ≠ 0 := by
        intro h
        rw [h] at eq
        have e := congrArg BitVec.toNat eq
        rw [baseNat bound] at e
        change 0x4292e0 = _ at e
        omega
      rw [beq_eq_false_iff_ne.mpr ne]
      exact .inr ⟨rfl,bound⟩

def ScanSaved (s t : View) := ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 6 → j ≠ 15 → t.g j = s.g j

private theorem dentLoop {s : View} {i : Nat} {best : Option Nat} (pc : s.pc = 0x20449a) (data : Data s.ram)
    (lo : 1 ≤ i) (lt : i < 256) (addr : s.g 0 + 0x4292e0 = base i)
    (idx : s.g 1 = num i) (hold : s.g 15 = slotWord best)
    (before : Minimum s.ram ((s.g 14).setWidth 32) (s.g 12) 1 i best) :
    ∃ t, Steps (fun _ => False) s t ∧ t.pc = 0x2044e0 ∧ t.ram = s.ram ∧
      ScanSaved s t ∧ t.g 15 = slotWord (nextChild s.ram ((s.g 14).setWidth 32) (s.g 12)) := by
  obtain ⟨v,new,z,q,mem,g,h,win⟩ := dentSelect pc data lo lt addr idx hold before
  have a : v.g 0 + 0x4292e0 = base i := by rw [g 0 (by decide) (by decide) (by decide),addr]
  have b := (g 1 (by decide) (by decide) (by decide)).trans idx
  obtain ⟨u,f,m,r,ax,cx,branch⟩ := dentAdvance q lt a b
  have eq := m.trans mem
  have keep : ScanSaved s u := fun j a b c d e => (r _ a b).trans (g _ c d e)
  have saved := (r 15 (by decide) (by decide)).trans h
  rcases branch with ⟨p,last⟩|⟨p,lim⟩
  · rw [last] at win
    exact ⟨_,z.trans f,p,eq,keep,saved.trans (congrArg slotWord
      (minimumUnique win (next_child_minimum _ _ _)))⟩
  have ry := keep 14 (by decide) (by decide) (by decide) (by decide) (by decide)
  have ro := keep 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have w : Minimum u.ram ((u.g 14).setWidth 32) (u.g 12) 1 (i+1) new := by
    rw [eq,ry,ro]
    exact win
  obtain ⟨t,y,endPC,ram,other,dst⟩ := dentLoop p (eq.symm ▸ data) (by omega) lim ax cx saved w
  rw [eq,ry,ro] at dst
  exact ⟨_,(z.trans f).trans y,endPC,ram.trans eq,
    fun j a b c d e => (other _ a b c d e).trans (keep _ a b c d e),dst⟩
termination_by 256 - i

theorem getdents_next (o : Ordinary r) (h : Reached r k root 0x20446b)
    (map : Direct.Mapped r k root) (data : Data (r.state k).cpu.external) :
    let m := (r.state k).cpu.external
    let dir := (reg (stage r k) 14).setWidth 32
    let off := reg (stage r k) 12
    let next := nextChild m dir off
    ∃ l, Reached r l root (if next = none then 0x204457 else 0x2044ea) ∧
      reg (stage r l) 15 = slotWord next ∧ Minimum m dir off 1 256 next ∧
      (∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 6 → j ≠ 15 → reg (stage r l) j = reg (stage r k) j) ∧
      Flow r k l (fun _ => False) ∧ Preserved r k l .none := by
  let s := Code.initial r k 0x20446b
  let dir := (s.g 14).setWidth 32
  let off := s.g 12
  let v := nextChild s.ram dir off
  have z := Steps.refl (fun _ => False) s
  have a := z.next i20446b rfl trivial
  have b := a.next i204471 rfl trivial
  have c := b.next i204478 rfl trivial
  have e := c.next i20447d rfl trivial
  have empty : Minimum s.ram dir off 1 1 none := fun j l u => False.elim (by omega)
  obtain ⟨t,y,pc,_,save,res⟩ := dentLoop (s := i20447d.step (i204478.step
    (i204471.step (i20446b.step s)))) (best := none) (i := 1) rfl data (by decide) (by decide)
    (by change 0xffffffffffdfb868#64 + 0x4292e0 = base 1; decide) rfl rfl empty
  have val : t.g 15 = slotWord v := res
  have min : Minimum s.ram dir off 1 256 v := next_child_minimum _ _ _
  have br : (if condHolds 4 (cmpSpec ((t.g 15).setWidth 32) 0xffffffff#32)
      then 0x204457#64 else 0x2044ea) = (if v = none then 0x204457 else 0x2044ea) := by
    rw [val]
    generalize eq : v = a at min ⊢
    cases a with
    | none => rfl
    | some i =>
      have idx : (slotWord (some i)).setWidth 32 ≠ 0xffffffff#32 := by
        rw [slotWord,narrowIndex min.2.1]; exact active32 min.2.1
      exact nextByNe idx
  have f := y.next i2044e0 pc trivial
  have g := f.next i2044e4 rfl rfl
  obtain ⟨l,u⟩ := (e.trans g).run o h map beginView
  refine ⟨l,u.dest br,(u.model.regs 15).trans val,min,?_,u.flow,?_⟩
  · intro j h0 h1 h2 h6 h15
    have eq := save j h0 h1 h2 h6 h15
    refine (u.model.regs j).trans (eq.trans ?_)
    change put (put (put s.g 15 _) 0 _) 1 _ j = s.g j
    rw [put,ite_eq_right h1,put,ite_eq_right h0,put,ite_eq_right h15]
  · exact preserve (sp := s.g 4) (B := fun _ => False)
      (u.flow.allow fun _ h => False.elim h)

set_option maxRecDepth 2500
set_option maxHeartbeats 250000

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

theorem exec_resolved {tgt : Option Nat} (o : Ordinary r) (h : Reached r k root 0x205039)
    (map : Direct.Mapped r k root) (w : Window (r.state k).cpu.external sp)
    (ptr : reg (stage r k) 4 = sp - num 48 + 8) (bp : reg (stage r k) 5 = sp-8)
    (cell : Contains (r.state k).cpu.external sp ret) (low : ret.toNat < 2^32)
    (data : Data (r.state k).cpu.external) (proc : reg (stage r k) 14 = Roles.procAddr who)
    (zero : reg (stage r k) 0 = 0) (idx : execTarget (r.state k).cpu.external
      (reg (stage r k) 5) = target32 tgt) (bound : ∀ j, tgt = some j → j < 256)
    (dest : LowArea (r.state k).cpu.external (reg (stage r k) 3) 4)
    (outside : 0x629300 ≤ (reg (stage r k) 3).toNat)
    (sep : sp.toNat + 8 ≤ (reg (stage r k) 3).toNat ∨
      (reg (stage r k) 3).toNat + 4 ≤ sp.toNat - 40) :
    let m := (r.state k).cpu.external
    let out := reg (stage r k) 3
    let rv := match tgt with
      | none => enoent
      | some j => if executable m who j then (0 : Word) else eacces
    ∃ l, Reached r l root ret ∧ reg (stage r l) 4 = sp + 8 ∧ reg (stage r l) 0 = rv ∧
      (rv = 0 → memLoad (r.state l).cpu.external out 32 = target32 tgt) ∧
      Flow r k l (fun x => rv = 0 ∧ RangeMask out 4 x) ∧ Preserved r k l .none := by
  have areas := exec_fields data bound (targetBacked w bp) idx dest outside who
  rw [← proc,← zero] at areas
  obtain ⟨l,pc,rsp,ans,stored,fl,pr⟩ := exec_through_ret o h map w ptr cell low areas sep
  have verdict := exec_verdict (out := reg (stage r k) 3) who bound idx 0 []
  rw [← proc,← zero] at verdict
  rw [verdict] at ans stored fl
  have exactOut := fun yes => (stored yes).trans idx
  cases tgt with
  | none => exact ⟨l,pc,rsp,ans,exactOut,fl,pr⟩
  | some j =>
    have eq : (execResult (r.state k).cpu.external who (reg (stage r k) 3) (.ok 0 (some j) [])).1 =
        if executable (r.state k).cpu.external who j then (0 : Word) else eacces := by
      rw [execResult]
      split <;> rfl
    rw [eq] at ans exactOut fl
    exact ⟨l,pc,rsp,ans,exactOut,fl,pr⟩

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

private theorem scratchBatch {buf : Word} {live : Present}
    (d : Data m) (cap : n ≤ chunkMax) (span : Span live buf.toNat n)
    (resident : Resident m who buf n) :
    Direct.Batch m Pipes.scratch (userByte who buf) n := by
  refine ⟨⟨fun _ h => scratch_place cap h,?_,?_⟩,user_range who span resident,
    fun _ hi _ hj => scratch_apart who span cap hi hj,fun _ hi _ hj => userByte_inj who span hi hj⟩
  · intro i lt
    have hi := Nat.lt_of_lt_of_le lt cap
    have := Pipes.scratchVal hi
    unfold chunkMax at hi
    exact d _ (by omega) (by omega)
  · intro i lt
    have hi := Nat.lt_of_lt_of_le lt cap
    have h0 : (Pipes.scratch 0).toNat < 2^32 := by
      have := Pipes.scratchVal (i := 0) (by decide); omega
    have hI : (Pipes.scratch i).toNat < 2^32 := by
      have := Pipes.scratchVal hi; unfold chunkMax at hi; omega
    rw [Direct.virtualAt,ite_eq_left h0,Direct.virtualAt,ite_eq_left hI]
    unfold Pipes.scratch num
    rw [show (0x629980 : Word) + BitVec.ofNat 64 0 = 0x629980 by decide]

private theorem copyByteEq (eq : m'[x]? = m[y]?) : memLoad m' x 8 = memLoad m y 8 := by
  rw [memLoad_8,memLoad_8]
  exact congrArg (fun b : Option UInt8 => (b.getD 0).toBitVec) eq

private theorem lowMove (a : LowArea (r.state k).cpu.external x n) (fl : Flow r k l P) :
    LowArea (r.state l).cpu.external x n := by
  refine ⟨⟨a.1.lo,a.1.hi,?_⟩,a.2⟩
  intro j hj
  have := a.2
  exact fl.live _ (.inl (by rw [a.1.addr hj]; omega)) (a.1.live j hj)

private theorem ofileBacked (d : Data m) (file : Fin 128) :
    LowArea m (ofileAddr file + 16) 8 := by
  have bd := ofileAddr_bounds file
  have pos : (ofileAddr file + 16).toNat = (ofileAddr file).toNat + 16 :=
    Pipes.small_add (i := 16) (by omega)
  exact Live.area d (by decide) (by decide) (by omega) (by omega)

private theorem fileSlot (w : Window (r.state k).cpu.external sp)
    (bp : reg (stage r k) 5 = sp - 8) :
    LowArea (r.state k).cpu.external (savedOfile r k) 8 ∧
      (savedOfile r k).toNat = sp.toNat - 56 := by
  have lo := w.lo
  have hi := w.hi
  have eq : savedOfile r k = sp - 56 := by
    unfold savedOfile
    rw [bp,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]
    rfl
  have pos : (savedOfile r k).toNat = sp.toNat - 56 := by
    rw [eq,sub_word_toNat (by change 56 ≤ sp.toNat; omega)]; rfl
  exact ⟨w.stack.area (by omega) (by omega) (by omega) (by omega),pos⟩

theorem getdents_copy_ret {buf : Word} {live : Present} {is : List Nat} (file : Fin 128)
    (o : Ordinary r) (map : Direct.Mapped r k root)
    (call : AtCall r k root 0x205b90 0x2045ba (sp - num 96) (Roles.procAddr who)
      buf 0x629980 (num n))
    (w : Window (r.state k).cpu.external sp) (bp : reg (stage r k) 5 = sp-8)
    (cell : Contains (r.state k).cpu.external sp ret) (low : ret.toNat < 2^32)
    (data : Data (r.state k).cpu.external)
    (which : memLoad (r.state k).cpu.external (savedOfile r k) 64 = ofileAddr file)
    (count : reg (stage r k) 15 = num n)
    (bytes : n = 72 * is.length)
    (packed : ImageAt (r.state k).cpu.external Pipes.scratch (pack (r.state k).cpu.external is))
    (words : BulkRow who (r.state k).cpu.external)
    (sparse : Sparse (homeOf who) live (r.state k).cpu.external)
    (span : Span live buf.toNat n) (pos : 0 < n) (cap : n ≤ chunkMax)
    (res : Resident (r.state k).cpu.external who buf n) :
    ∃ l, Reached r l root ret ∧ reg (stage r l) 4 = sp + 8 ∧ reg (stage r l) 0 = num n ∧
      ImageAt (r.state l).cpu.external (userByte who buf) (pack (r.state k).cpu.external is) ∧
      fileOffset (r.state l).cpu.external file = reg (stage r k) 12 ∧
      Flow r k l (Mask (sp - num 96) (Direct.Seen (userByte who buf) n) (.offset file)) ∧
      Preserved r k l (.offset file) := by
  have lo := w.lo
  have hi := w.hi
  have loc : (sp - num 96).toNat = sp.toNat - 96 := by
    rw [sub_word_toNat (by change 96 ≤ sp.toNat; omega)]; rfl
  have room : Space (r.state k).cpu.external (sp - num 96) 11 :=
    w.space (by omega) (by omega)
  have batch := scratchBatch data cap span res
  obtain ⟨back,zero,mv⟩ := procedure (d := true) o call (by decide) room map words sparse
    span pos cap batch (toBegins who buf)
  let j := k + copyCost buf n
  have next : Direct.Mapped r j root := by
    apply mv.flow.mapped map
    intro x hx hit
    have a : 0x1a00000 ≤ x.toNat := hx.1
    rcases hit with h|⟨i,lt,rfl⟩
    · have := h.2; omega
    exact (userByte_place who span lt).noTable hx
  have preserved (x : Word) (b : LowArea (r.state k).cpu.external x 8)
      (l : (sp - num 96).toNat ≤ x.toNat) :
      memLoad (r.state j).cpu.external x 64 = memLoad (r.state k).cpu.external x 64 := by
    refine flowMemLoadEq mv.flow x 64 b.2 ?_
    intro i lt hit
    have := b.2
    have e := Pipes.small_add (a := x) (i := i) (by omega)
    rcases hit with h|⟨t,lt,eq⟩
    · have := h.2; omega
    have := (userByte_bounds who span lt).1
    rw [eq] at e
    omega
  obtain ⟨slot,whereSlot⟩ := fileSlot w bp
  have address : savedOfile r j = savedOfile r k := by
    unfold savedOfile
    rw [back.keep 5 (by decide) (by decide)]
  have id : memLoad (r.state j).cpu.external (savedOfile r j) 64 = ofileAddr file := by
    rw [address,preserved _ slot (by omega),which]
  have saved : LowArea (r.state j).cpu.external (savedOfile r j) 8 := by
    rw [address]; exact lowMove slot mv.flow
  have top : memLoad (r.state j).cpu.external sp 64 = ret := by
    rw [preserved sp (w.stack.area (by omega) (by omega) (by omega) (by omega)) (by omega),cell.value]
  obtain ⟨l,pc,rsp,rv,off,f⟩ := dentCommit o back.dest next file saved id
    (lowMove (ofileBacked data file) mv.flow) (w.move mv.flow) back.ptr top low zero
  have flow : Flow r k l (Mask (sp - num 96) (Direct.Seen (userByte who buf) n) (.offset file)) := by
    refine (mv.flow.allow ?_).trans (f.allow (fun _ h => .inr (.inr h)))
    rintro x (a|⟨i,lt,rfl⟩)
    · exact .inl a
    have := (userByte_bounds who span lt).1
    exact .inr (.inl ⟨by omega,i,lt,rfl⟩)
  refine ⟨l,pc,rsp,rv.trans ((back.keep 15 (by decide) (by decide)).trans count),?_,
    off.trans (back.keep 12 (by decide) (by decide)),flow,preserve flow⟩
  intro i lt
  have bound : i < n := by rw [pack_size] at lt; omega
  have remote := (userByte_bounds who span bound).1
  have unchanged := f.frame (userByte who buf i) (.inr (.inr remote)) (by
    intro hit
    have := editBounds hit
    omega)
  exact (copyByteEq (unchanged.trans (mv.copied i bound))).trans (packed i lt)

private theorem Data.move (a : Data (r.state k).cpu.external) (fl : Flow r k l P) :
    Data (r.state l).cpu.external :=
  fun z h g => fl.live z (.inl (by omega)) (a z h g)

private theorem readOnly (fl : Flow r k l (fun _ => False)) (x : Word) (bits : Nat)
    (h : x.toNat + bits/8 ≤ 0x1600000) :
    memLoad (r.state l).cpu.external x bits = memLoad (r.state k).cpu.external x bits :=
  flowMemLoadEq fl x bits h (fun _ _ => id)

private theorem nodeField (d : Data m) (lt : i < 256) (j n : Nat) (h : j+n ≤ 0x2068) :
    InodeField m (base i + num j) n := by
  have := baseNat lt
  have := displaced (base i) j (by omega)
  exact ⟨(Live.area d (x := base i + num j) (n := n) (by decide) (by decide)
    (by omega) (by omega)).1,by omega⟩

private theorem slotField (w : Window m sp) (bp : x = sp-8)
    (j : Nat) (le : n ≤ j) (hi : j ≤ 56) (off : y = -num j) :
    FrameField m (x+y) n x := by
  have a := w.lo
  have b := w.hi
  have bpVal : x.toNat = sp.toNat - 8 := by rw [bp,sub8_toNat (by omega)]
  have nval := num_small (i := j) (by omega)
  have pos : (x+y).toNat = x.toNat - j := by
    rw [off,← BitVec.sub_eq_add_neg,sub_word_toNat (by omega),nval]
  exact ⟨(w.stack.area (x := x+y) (n := n) (by omega) (by omega) (by omega) (by omega)).1,
    by omega,by omega,by omega⟩

theorem stat_areas (d : Data m) (w : Window m sp) (bp : x = sp-8)
    (lt : i < 256) : StatAreas m (inodeOffset (BitVec.ofNat 32 i)) x := by
  have id : inodeOffset (BitVec.ofNat 32 i) + 0x222ae0 = base i + num 0 := fieldEq lt 0
  have sz : inodeOffset (BitVec.ofNat 32 i) + 0x222ae8 = base i + num 8 := fieldEq lt 8
  have md : inodeOffset (BitVec.ofNat 32 i) + 0x222af0 = base i + num 16 := fieldEq lt 16
  have ow : inodeOffset (BitVec.ofNat 32 i) + 0x222af4 = base i + num 20 := fieldEq lt 20
  constructor
  · rw [id]; exact nodeField d lt 0 8 (by decide)
  · rw [sz]; exact nodeField d lt 8 8 (by decide)
  · rw [md]; exact nodeField d lt 16 4 (by decide)
  · rw [ow]; exact nodeField d lt 20 4 (by decide)
  · exact slotField w bp 56 (by decide) (by decide) (by decide)
  · exact slotField w bp 48 (by decide) (by decide) (by decide)
  · exact slotField w bp 40 (by decide) (by decide) (by decide)
  · exact slotField w bp 36 (by decide) (by decide) (by decide)
  · exact slotField w bp 32 (by decide) (by decide) (by decide)

private theorem widePresent {idx : Dword} (lt : i < 256) (e : idx = BitVec.ofNat 32 i) :
    idx.setWidth 64 ≠ (0xffffffff#32).setWidth 64 := by
  rw [e]
  intro h
  have := congrArg (BitVec.setWidth 32) h
  rw [lo_of_setWidth64,lo_of_setWidth64] at this
  exact active32 lt this

private theorem returnMissing (c : Caller) (o : Ordinary r)
    (h : Reached r l root c.epilogue) (map : Direct.Mapped r l root)
    (flow : Flow r k l (fun _ => False)) (w : Window (r.state k).cpu.external sp)
    (ptr : reg (stage r l) 4 = sp - num c.depth + 8)
    (cell : Contains (r.state k).cpu.external sp ret) (low : ret.toNat < 2^32)
    (rv : reg (stage r l) 0 = ans) :
    ∃ j, Reached r j root ret ∧ reg (stage r j) 4 = sp + 8 ∧ reg (stage r j) 0 = ans ∧
      Flow r k j (fun _ => False) ∧ Preserved r k j .none := by
  obtain ⟨j,pc,rsp,val,back⟩ := outerRet c o h map (w.move flow) ptr
    ((readOnly flow sp 64 cell.hi).trans cell.value) low
  have all := flow.trans back
  exact ⟨_,pc,rsp,val.trans rv,all,preserve (sp := sp) (B := fun _ => False)
    (all.allow fun _ h => False.elim h)⟩

theorem stat_missing (o : Ordinary r) (h : Reached r k root 0x204282)
    (map : Direct.Mapped r k root) (w : Window (r.state k).cpu.external sp)
    (bp : reg (stage r k) 5 = sp-8) (zero : reg (stage r k) 0 = 0)
    (target : execTarget (r.state k).cpu.external (reg (stage r k) 5) = 0xffffffff#32)
    (ptr : reg (stage r k) 4 = sp - num 80 + 8)
    (cell : Contains (r.state k).cpu.external sp ret) (low : ret.toNat < 2^32) :
    ∃ j, Reached r j root ret ∧ reg (stage r j) 4 = sp + 8 ∧ reg (stage r j) 0 = enoent ∧
      Flow r k j (fun _ => False) ∧ Preserved r k j .none := by
  let v := reg (stage r k) 0
  have branch : (if !((v &&& v) == 0) then 0x204302 else 0x204287) = (0x204287 : Word) := by unfold v; rw [zero]; rfl
  have a := beginSegment (fun _ => False) h map
  have b := a.next o i204282 rfl trivial
  have u := b.next o i204285 rfl rfl
  have t := u.next o i204287 branch (areaRead (targetBacked w bp) rfl)
  have e := t.next o i20428a rfl trivial
  have f := e.next o i20428f rfl trivial
  have g := f.next o i204292 rfl rfl
  have eq := congrArg (BitVec.setWidth 64) target
  have z := g.next o i2042da (nextByEq eq) trivial
  have y := z.next o i2042e1 rfl trivial
  exact returnMissing .stat o y.reach y.map y.flow w ((y.model.regs 4).trans ptr)
    cell low (y.model.regs 0)

theorem chmod_missing (o : Ordinary r) (h : Reached r k root 0x204342)
    (map : Direct.Mapped r k root) (w : Window (r.state k).cpu.external sp)
    (bp : reg (stage r k) 5 = sp-8) (zero : reg (stage r k) 0 = 0)
    (target : execTarget (r.state k).cpu.external (reg (stage r k) 5) = 0xffffffff#32)
    (ptr : reg (stage r k) 4 = sp - num 48 + 8)
    (cell : Contains (r.state k).cpu.external sp ret) (low : ret.toNat < 2^32) :
    ∃ j, Reached r j root ret ∧ reg (stage r j) 4 = sp + 8 ∧ reg (stage r j) 0 = enoent ∧
      Flow r k j (fun _ => False) ∧ Preserved r k j .none := by
  let v := reg (stage r k) 0
  have branch : (if ((v &&& v) == 0) then 0x204358 else 0x204347) = (0x204358 : Word) := by unfold v; rw [zero]; rfl
  have a := beginSegment (fun _ => False) h map
  have b := a.next o i204342 rfl trivial
  have u := b.next o i204345 rfl rfl
  have t := u.next o i204358 branch (areaRead (targetBacked w bp) rfl)
  have e := t.next o i20435b rfl trivial
  have f := e.next o i204360 rfl trivial
  have g := f.next o i204363 rfl rfl
  have eq := congrArg (BitVec.setWidth 64) target
  have z := g.next o i2043a1 (nextByEq eq) trivial
  have y := z.next o i2043a8 rfl trivial
  exact returnMissing .chmod o y.reach y.map y.flow w ((y.model.regs 4).trans ptr)
    cell low (y.model.regs 0)

theorem chmod_resolved (o : Ordinary r) (h : Reached r k root 0x204342)
    (map : Direct.Mapped r k root) (w : Window (r.state k).cpu.external sp)
    (bp : reg (stage r k) 5 = sp-8) (zero : reg (stage r k) 0 = 0)
    (data : Data (r.state k).cpu.external) (idx : Fin 256)
    (target : execTarget (r.state k).cpu.external (reg (stage r k) 5) = BitVec.ofNat 32 idx.val)
    (ptr : reg (stage r k) 4 = sp - num 48 + 8)
    (proc : reg (stage r k) 3 = Roles.procAddr who)
    (cell : Contains (r.state k).cpu.external sp ret) (low : ret.toNat < 2^32) :
    let m := (r.state k).cpu.external
    let allowed := owner m idx.val = uid m who
    ∃ l, Reached r l root ret ∧ reg (stage r l) 4 = sp + 8 ∧
      reg (stage r l) 0 = (if allowed then 0 else eperm) ∧
      (allowed → mode (r.state l).cpu.external idx.val =
        chmodBits (mode m idx.val) (lo (stage r k) 14)) ∧
      Flow r k l (fun x => allowed ∧ Edit.contains (.mode idx) x) ∧ Preserved r k l (.mode idx) := by
  let v := reg (stage r k) 0
  have branch : (if ((v &&& v) == 0) then 0x204358 else 0x204347) = (0x204358 : Word) := by unfold v; rw [zero]; rfl
  have a := beginSegment (fun _ => False) h map
  have b := a.next o i204342 rfl trivial
  have u := b.next o i204345 rfl rfl
  have t := u.next o i204358 branch (areaRead (targetBacked w bp) rfl)
  have e := t.next o i20435b rfl trivial
  have f := e.next o i204360 rfl trivial
  have g := f.next o i204363 rfl rfl
  have z := g.next o i204365 (nextByNe (widePresent idx.isLt target)) trivial
  have off : reg (stage r (k+7)) 1 = inodeOffset (BitVec.ofNat 32 idx.val) :=
    (z.model.regs 1).trans (congrArg inodeOffset target)
  have basePtr : reg (stage r (k+7)) 5 = reg (stage r k) 5 := z.model.regs 5
  have r3 : reg (stage r (k+7)) 3 = reg (stage r k) 3 := z.model.regs 3
  have r14 : reg (stage r (k+7)) 14 = reg (stage r k) 14 := z.model.regs 14

  have a' := stat_areas data w bp idx.isLt
  have md : modeAddr r (k+7) = base idx.val + 16 := by
    unfold modeAddr
    rw [off]; exact fieldEq idx.isLt 16
  have own : inodeUid r (k+7) = base idx.val + 20 := by
    unfold inodeUid
    rw [off]; exact fieldEq idx.isLt 20
  have user : callerUid r (k+7) = Roles.procAddr who + 0x2bc := by
    unfold callerUid; rw [r3,proc]
  have eq : (modeAddr r (k+7)).toNat = nodeBase idx + 16 := by
    have hn := baseNat idx.isLt
    have h : (base idx.val + 16).toNat = (base idx.val).toNat + 16 := displaced _ 16 (by omega)
    rw [md,h,hn]; rfl
  have ownerArea : LowArea (r.state k).cpu.external (inodeUid r (k+7)) 4 := by
    unfold inodeUid; rw [off]
    exact ⟨a'.uid.bytes,by have := a'.uid.endAddr; omega⟩
  have modeArea : LowArea (r.state k).cpu.external (modeAddr r (k+7)) 4 := by
    unfold modeAddr; rw [off]
    exact ⟨a'.mode.bytes,by have := a'.mode.endAddr; omega⟩
  have userArea : LowArea (r.state k).cpu.external (callerUid r (k+7)) 4 := by
    rw [user]; exact procField data who (n := 0x2bc) (by decide)
  have cell' : Contains (r.state (k+7)).cpu.external sp ret :=
    ⟨(w.move z.flow).cell (by omega) (Nat.le_refl _),(readOnly z.flow sp 64 cell.hi).trans cell.value⟩
  obtain ⟨l,pc,rsp,rv,write,flow,_⟩ := chmod_through_ret o z.reach z.map (w.move z.flow)
    ((z.model.regs 4).trans ptr) cell' low (lowMove ownerArea z.flow) (lowMove userArea z.flow)
    idx eq (lowMove modeArea z.flow)
  rw [readOnly z.flow _ 32 ownerArea.2,readOnly z.flow _ 32 userArea.2,own,user] at rv write flow
  unfold lo at write
  rw [readOnly z.flow _ 32 modeArea.2,md,r14] at write
  have all := (z.flow.allow (fun _ h => False.elim h)).trans flow
  exact ⟨l,pc,rsp,rv,write,all,preserve (sp := sp) (B := fun _ => False)
    (all.allow (fun _ h => .inr (.inr h.2)))⟩

theorem mkdir_present (o : Ordinary r) (h : Reached r k root 0x204628)
    (map : Direct.Mapped r k root) (w : Window (r.state k).cpu.external sp)
    (bp : reg (stage r k) 5 = sp-8) (zero : reg (stage r k) 0 = 0)
    (target : memLoad (r.state k).cpu.external (reg (stage r k) 5 + 0xffffffffffffffd0) 32 ≠
      0xffffffff#32)
    (ptr : reg (stage r k) 4 = sp - num 96 + 8)
    (cell : Contains (r.state k).cpu.external sp ret) (low : ret.toNat < 2^32) :
    ∃ j, Reached r j root ret ∧ reg (stage r j) 4 = sp + 8 ∧ reg (stage r j) 0 = eexist ∧
      Flow r k j (fun _ => False) ∧ Preserved r k j .none := by
  let v := reg (stage r k) 0
  have branch : (if ((v &&& v) == 0) then 0x204644 else 0x20462d) = (0x204644 : Word) := by
    unfold v; rw [zero]; rfl
  have field := slotField w bp (y := 0xffffffffffffffd0) (n := 4) 48
    (by decide) (by decide) (by decide)
  have area : LowArea (r.state k).cpu.external (reg (stage r k) 5 + 0xffffffffffffffd0) 4 :=
    ⟨field.bytes,by have := field.hi; have := field.top; omega⟩
  have a := beginSegment (fun _ => False) h map
  have b := a.next o i204628 rfl trivial
  have u := b.next o i20462b rfl rfl
  have t := u.next o i204644 branch (areaRead area rfl)
  have e := t.next o i204648 rfl trivial
  have f := e.next o i20464f rfl rfl
  have pc : Reached r (k+5) root 0x20462d := f.dest (by
    change (if !(condHolds 4 (cmpSpec (memLoad (r.state k).cpu.external
      (reg (stage r k) 5 + 0xffffffffffffffd0) 32) 0xffffffff#32)) then 0x20462d else 0x204651) = _
    rw [condHolds_4,cmpSpec_ZF]
    simp; exact target)
  exact returnMissing .mkdir o pc f.map f.flow w ((f.model.regs 4).trans ptr)
    cell low (f.model.regs 0)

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

def ZeroWrites (sp x : Word) (n : Nat) (z : Word) :=
  ScanWrites sp z ∨ RangeMask x n z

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

private theorem clearSlot (pc : s.pc = 0x2046f7) (w : Workspace s.ram (s.g 4))
    (lt : i < 256) (addr : s.g 3 + 0x222ae0 = base i) :
    ∃ t, Steps (ZeroWrites (s.g 4) (base i) 0x2068) s t ∧
      t.pc = 0x20470d ∧ t.g 4 = s.g 4 ∧ t.g 5 = s.g 5 ∧ t.g 14 = base i ∧
      t.g 3 = s.g 3 ∧ t.g 12 = s.g 12 ∧ t.g 13 = s.g 13 ∧ t.g 15 = s.g 15 ∧
      (∀ j < 0x2068, atByte t.ram (base i) j = 0) := by
  have lo := w.low
  have hi := w.high
  have e := sub8_toNat (a := s.g 4) (by omega)
  have f := sub8_toNat (a := s.g 4-8) (by omega)
  have a := Steps.refl (ScanWrites (s.g 4)) s
  have a1 := a.next i2046f7 pc trivial
  have a2 := a1.next i2046fe rfl trivial
  have a3 := a2.next i204703 rfl trivial
  have a4 := a3.next i204706 rfl trivial
  have a5 := a4.next i204708 rfl (w.push rfl
    (by change _ ≤ (s.g 4 - 8).toNat; omega) (by change (s.g 4 - 8).toNat + 8 ≤ _; omega))
  have a6 := a5.next i206ef0 rfl (w.store.push rfl
    (by change _ ≤ (s.g 4-8-8).toNat; omega) (by change (s.g 4-8-8).toNat + 8 ≤ _; omega))
  have a7 := a6.next i206ef1 rfl trivial
  have a8 := a7.next i206ef4 rfl trivial
  have a9 := a8.next i206ef7 rfl trivial
  have a10 := a9.next i206efa rfl rfl
  have a11 := a10.next i206efc (by
    let size := (0x2068#32).setWidth 64
    change (if ((size &&& size) == 0) then 0x206f0c else 0x206efc) = (0x206efc : Word)
    unfold size; decide) trivial
  have a12 := a11.next i206efe rfl trivial
  let m := memStore (memStore s.ram (s.g 4-8) (0x20470d#64)) (s.g 4-8-8) (s.g 5)
  have ws : Workspace m (s.g 4) := w.store.store
  have bp : memLoad m (s.g 4-8-8) 64 = s.g 5 :=
    memLoad_memStore _ _ (by decide) (by decide) _
  have top : memLoad m (s.g 4-8) 64 = 0x20470d := by
    unfold m
    rw [apart _ (by omega) (by omega) (by omega)]
    exact memLoad_memStore _ _ (by decide) (by decide) _
  have clear (q : Word) : ((q.setWidth 32) ^^^ (q.setWidth 32)).setWidth 64 = 0 := by simp
  have value : (((s.g 6).setWidth 32 ^^^ (s.g 6).setWidth 32).setWidth 64).setWidth 8 = 0 := by
    rw [clear]; rfl
  let v := i206efe.step (i206efc.step (i206efa.step (i206ef7.step (i206ef4.step (i206ef1.step
    (i206ef0.step (i204708.step (i204706.step (i204703.step (i2046fe.step (i2046f7.step s)))))))))))
  have := baseNat lt
  obtain ⟨t,z,q,ptr,bp',keep,bytes⟩ := zeroReturn (s := v) (n := 0x2068) rfl ws rfl bp top
    (by decide) addr rfl value (clear (s.g 1)) (by decide) (by decide) (by omega) (by omega)
  have front := a12.weaken (Q := ZeroWrites (s.g 4) (base i) 0x2068) (fun _ a => .inl a)
  exact ⟨_,front.trans (z.weaken fun _ b => .inr b),q,ptr,bp',
    (keep 14 (by decide) (by decide) (by decide)).trans addr,
    keep 3 (by decide) (by decide) (by decide),keep 12 (by decide) (by decide) (by decide),
    keep 13 (by decide) (by decide) (by decide),keep 15 (by decide) (by decide) (by decide),bytes⟩

private theorem workAtMkdir (w : Window m sp) (d : Data m) (ptr : x = sp - num 96 + 8) :
    Workspace m x := by
  have lo := w.lo
  have hi := w.hi
  have pos : (sp - num 96).toNat = sp.toNat - 96 := by
    rw [sub_word_toNat (by change 96 ≤ sp.toNat; omega)]; rfl
  have val : x.toNat = sp.toNat - 96 + 8 := by
    rw [ptr,show (sp - num 96 + 8).toNat = (sp - num 96).toNat + 8 from
      displaced _ 8 (by omega),pos]
  exact ⟨d,by omega,by omega,fun z l h => w.stack z (by omega) (by omega)⟩

private theorem slotSmall (h : i < 256) : num i ≠ 0xffffffff := by
  intro e
  have a := congrArg BitVec.toNat e
  rw [num_small (by omega)] at a
  change i = 4294967295 at a
  omega

theorem mkdir_scan_clear (o : Ordinary r) (h : Reached r k root 0x2046e0)
    (map : Direct.Mapped r k root) (w : Window (r.state k).cpu.external sp)
    (data : Data (r.state k).cpu.external) (ptr : reg (stage r k) 4 = sp - num 96 + 8)
    (cell : Contains (r.state k).cpu.external sp ret) (low : ret.toNat < 2^32)
    (idx : reg (stage r k) 13 = 1) (namePtr : reg (stage r k) 12 = 0x224b70) :
    let m := (r.state k).cpu.external
    (freeSlot m = none ∧
      ∃ j, Reached r j root ret ∧ reg (stage r j) 4 = sp + 8 ∧ reg (stage r j) 0 = enospc ∧
        Flow r k j (fun _ => False) ∧ Preserved r k j .none) ∨
    ∃ i : Fin 256, freeSlot m = some i.val ∧ 1 ≤ i.val ∧ ino m i.val = 0 ∧
      (∀ j, 1 ≤ j → j < i.val → ino m j ≠ 0) ∧
      ∃ l, Reached r l root 0x20470d ∧ reg (stage r l) 4 = reg (stage r k) 4 ∧
        reg (stage r l) 5 = reg (stage r k) 5 ∧ reg (stage r l) 14 = base i.val ∧
        reg (stage r l) 3 + 0x222ae0 = base i.val ∧ reg (stage r l) 12 = name i.val ∧
        reg (stage r l) 13 = num i.val ∧ reg (stage r l) 15 = 0 ∧
        (∀ j < 0x2068, atByte (r.state l).cpu.external (base i.val) j = 0) ∧
        (∀ old : Fin 256, ino m old.val ≠ 0 → ∀ x : Word, nodeBase old ≤ x.toNat →
          x.toNat < nodeBase old + 0x2068 → (r.state l).cpu.external[x]? = m[x]?) ∧
        Flow r k l (ZeroWrites (reg (stage r k) 4) (base i.val) 0x2068) ∧
        Preserved r k l (.allocate i) := by
  let s := Code.initial r k 0x2046e0
  have room : Workspace s.ram (s.g 4) := workAtMkdir w data ptr
  obtain ⟨t,v,z,mem,rsp,bp,first,exit⟩ := allocLoop (s := s) (i := 1) rfl data idx namePtr
    (by decide) 255 rfl
  have free := free_first s.ram
  have eq := first.agree free
  rcases exit with ⟨sentinel,pc,rv⟩|⟨i,lt,chosen,pc,index,field,nm,zero⟩
  · have none : freeSlot s.ram = none := by
      cases e : freeSlot s.ram with
      | none => rfl
      | some j =>
        rw [e] at free eq
        exact False.elim (slotSmall free.2.1 (eq.symm.trans sentinel))
    obtain ⟨l,u⟩ := z.run o h map beginView
    exact .inl ⟨none,returnMissing .mkdir o (u.dest pc) u.map u.flow w
      ((u.model.regs 4).trans (rsp.trans ptr)) cell low ((u.model.regs 0).trans rv)⟩
  have selected : freeSlot s.ram = some i := by
    cases e : freeSlot s.ram with
    | none =>
      rw [e] at eq
      exact False.elim (slotSmall lt (chosen.symm.trans eq))
    | some j =>
      rw [e] at free eq
      have e' : num j = num i := eq.symm.trans chosen
      have cmp := congrArg BitVec.toNat e'
      have := free.2.1
      rw [num_small (by omega),num_small (by omega)] at cmp
      rw [cmp]
  rw [selected] at free
  have fresh : Workspace t.ram (t.g 4) := by rw [mem,rsp]; exact room
  obtain ⟨u,y,q,ptr',bp',area,rbx,r12,r13,r15,bytes⟩ := clearSlot pc fresh lt field
  rw [rsp] at y
  have all := (z.weaken (fun _ h => False.elim h)).trans y
  obtain ⟨l,b⟩ := all.run o h map beginView
  have baseAddr := baseNat lt
  let slot : Fin 256 := ⟨i,lt⟩
  have pr : Preserved r k l (.allocate slot) := by
    have lo := room.low
    have hi := room.high
    have := displaced _ 96 hi
    apply preserve (sp := s.g 4 + num 96) (B := pathBuffers)
    apply b.flow.allow
    rintro x (a|a)
    · unfold ScanWrites at a
      exact .inl ⟨by omega,by omega⟩
    · unfold RangeMask at a
      have pos : nodeBase slot = (base i).toNat := baseAddr.symm
      exact .inr (.inr (.inl (by rw [pos]; exact a)))
  refine .inr ⟨slot,selected,free.1,free.2.2.1,free.2.2.2,l,b.dest q,
    (b.model.regs 4).trans (ptr'.trans rsp),(b.model.regs 5).trans (bp'.trans bp),
    (b.model.regs 14).trans area,?_,(b.model.regs 12).trans (r12.trans nm),
    (b.model.regs 13).trans (r13.trans (index.trans chosen)),(b.model.regs 15).trans (r15.trans zero),
    ?_,mkdir_existing pr free.2.2.1,b.flow,pr⟩
  · exact (congrArg (· + 0x222ae0) ((b.model.regs 3).trans rbx)).trans field
  · intro j hj
    change j < 0x2068 at hj
    have := displaced (base i) j (by omega)
    change memLoad (r.state l).cpu.external (base i + num j) 8 = 0
    refine (memLoad_eq_of_bytes _ u.ram _ _ ?_).trans (bytes j hj)
    intro a ha
    have := Pipes.small_add (a := base i + num j) (i := a) (by omega)
    exact b.model.mem _ (.inl (by omega))

end Spec
end RamfsPath
end JobChannel.HTTPS.Agent.Low
