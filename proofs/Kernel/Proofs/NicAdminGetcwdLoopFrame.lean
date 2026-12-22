import Kernel.Proofs.NicAdminGetcwdLoop
import Kernel.Proofs.NicAdminGetcwdTail

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false

def LoopKeep (p : Addr) : Prop :=
  ¬ (0x123fea0 ≤ p.toNat ∧ p.toNat < 0x123fec0) ∧ ¬ (0x123fed8 ≤ p.toNat ∧ p.toNat < 0x123fee8) ∧
    ¬ (0x629300 ≤ p.toNat ∧ p.toNat < 0x629400)

theorem LoopKeep.store {m n : Ram} (f : Frame LoopKeep m n) {k : Nat} (a : Addr) (v : BitVec k)
    (w : ∀ p : Addr, a.toNat ≤ p.toNat → p.toNat < a.toNat + k/8 → ¬ LoopKeep p)
    (hi : a.toNat + k/8 ≤ 2^64) : Frame LoopKeep m (memStore n a v) :=
  Frame.afterWrite _ _ _ f hi fun p hp l u => w p l u hp

theorem NameLen.frameK {m n : Ram} {c : BitVec 32} {L : Nat} (small : c.toNat < 256)
    (f : Frame LoopKeep m n) (h : NameLen m (nameAddr c) L) : NameLen n (nameAddr c) L := by
  have rd (t : Nat) (ht : t < 60) : memLoad n (nameAddr c + bump t) 8 = memLoad m (nameAddr c + bump t) 8 := by
    apply f.load
    refine ⟨by rw [nameByte c small t ht]; omega,by rw [nameByte c small t ht]; omega,fun p lo hi => ?_⟩
    rw [nameByte c small t ht] at lo hi
    unfold LoopKeep
    omega
  obtain ⟨le,nz,z⟩ := h
  refine ⟨le,fun t ht => ?_,fun lt => ?_⟩
  · rw [rd t (by omega)]
    exact nz t ht
  · rw [rd L lt]
    exact z lt

theorem headToDoneK {c : BitVec 32} {pos : Addr} {k L : Nat} {m0 : Ram} {y : View}
    (h : LoopHead c pos k y) (fr : Frame LoopKeep m0 y.ram) (small : c.toNat < 256)
    (len : NameLen m0 (nameAddr c) L) :
    SysTransition.History.Safe.Proof (8 + strnlenCost L) y (KDone c pos k L y) := by
  refine (levelStart h).bind fun z a => ?_
  have frz : Frame LoopKeep m0 z.ram := by
    rw [a.mem]
    exact LoopKeep.store (LoopKeep.store fr _ _ (by intro p l u; unfold LoopKeep; simp only [BitVec.reduceToNat] at l u; omega) (by decide)) _ _
      (by intro p l u; unfold LoopKeep; simp only [BitVec.reduceToNat] at l u; omega) (by decide)
  have nm := nameNat c small
  apply AvoidCert.atPc a.pc
  refine (strnlen_cost z.regs z.flags z.ram a.sp a.bound (by rw [a.name]; exact nameInputs c small)
    (by rw [a.name,nm]; omega) (by rw [a.mem]; exact word64_at _ _ _)
    (by rw [a.name]; exact NameLen.frameK small frz len)).weaken fun w d => ?_
  have kz (t : Nat) (ht : t < 32) (nt : t ∉ [0,4]) : w.regs[t] = z.regs[t] := d.keep t ht nt
  have ky (t : Nat) (ht : t < 32) (nt : t ∉ [0,4,6,7,12,13]) : z.regs[t] = y.regs[t] := a.keep t ht nt
  refine ⟨d.pc,d.len,d.sp,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [kz 5 (by decide) (by decide),ky 5 (by decide) (by decide)]
    exact h.bp
  · rw [kz 12 (by decide) (by decide)]
    exact a.saved
  · rw [kz 13 (by decide) (by decide)]
    exact a.nm
  · rw [kz 14 (by decide) (by decide),ky 14 (by decide) (by decide)]
    exact h.rpos
  · rw [kz 15 (by decide) (by decide),ky 15 (by decide) (by decide)]
    exact h.depth
  · rw [kz 3 (by decide) (by decide),ky 3 (by decide) (by decide)]
    exact h.bl
  · rw [d.mem,a.mem,ky 5 (by decide) (by decide),h.bp]

theorem doneToAfterK {c : BitVec 32} {pos : Addr} {k L : Nat} {m0 : Ram} {y w : View}
    (d : KDone c pos k L y w) (fr : Frame LoopKeep m0 y.ram) (small : c.toNat < 256)
    (fit : L + 1 ≤ pos.toNat) (lpos : pos.toNat ≤ 0xff) (ls : L ≤ 60) :
    SysTransition.History.Safe.Proof (11 + PrepCopy.Bus.cost L) w (fun v => AfterCopy c pos L v ∧
      v.regs[15] = BitVec.ofNat 64 k ∧ Frame LoopKeep m0 v.ram) := by
  have bl : (bump L).toNat = L := by rw [bump,addr_nat (by omega)]
  have fitB : (bump L + 1).toNat ≤ pos.toNat := by
    rw [BitVec.toNat_add,bl]
    simp only [BitVec.reduceToNat]
    omega
  refine (levelFit c pos L d.pc d.rax d.sp d.bp d.r12 d.r13 d.r14 fitB).bind fun u a => ?_
  have dn := dstNat pos L fit lpos ls
  have nn := nameNat c small
  refine (memcpyGetcwd (levelCaller a small fit lpos ls)
    (fun _ => ⟨by rw [nn]; omega,by rw [nn]; omega,fun q lo hi => by
      rw [nn] at lo hi
      exact SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)⟩)
    (by rw [dn]; omega) (by rw [dn]; omega)).weaken fun v p => ?_
  have kv (t : Nat) (ht : t < 32) (nt : t ∉ [0,1,2,4,7]) : v.regs[t] = u.regs[t] := p.regs t ht nt
  have ku (t : Nat) (ht : t < 32) (nt : t ∉ [1,2,3,4,6,7,12]) : u.regs[t] = w.regs[t] := a.keep t ht nt
  have frU : Frame (PrepCopy.outside 0x123fea0 ((pos - bump L) + 0x629300) L) u.ram v.ram := p.frame
  have frW : Frame LoopKeep m0 w.ram := by
    rw [d.mem]
    exact LoopKeep.store (LoopKeep.store (LoopKeep.store fr _ _ (by intro p l u; unfold LoopKeep; simp only [BitVec.reduceToNat] at l u; omega)
      (by decide)) _ _ (by intro p l u; unfold LoopKeep; simp only [BitVec.reduceToNat] at l u; omega) (by decide)) _ _ (by intro p l u; unfold LoopKeep; simp only [BitVec.reduceToNat] at l u; omega)
      (by decide)
  have frU' : Frame LoopKeep m0 u.ram := by
    rw [a.mem]
    exact LoopKeep.store (LoopKeep.store frW _ _ (by intro p l u; unfold LoopKeep; simp only [BitVec.reduceToNat] at l u; omega) (by decide)) _ _
      (by intro p l u; unfold LoopKeep; simp only [BitVec.reduceToNat] at l u; omega) (by decide)
  have frV : Frame LoopKeep m0 v.ram :=
    frU'.trans (frU.mono fun q hq => by
      unfold PrepCopy.outside Window
      unfold LoopKeep at hq
      rw [dn]
      simp only [BitVec.reduceToNat]
      omega)
  have idx : memLoad v.ram 0x123feb8 64 = BitVec.ofNat 64 (8296 * c.toNat) := by
    rw [frU.load ⟨by decide,by decide,fun q lo hi => by
      unfold PrepCopy.outside Window
      rw [dn]
      simp only [BitVec.reduceToNat] at lo hi ⊢
      omega⟩,a.mem,
      read_past _ _ _ _ _ (by unfold Separate; simp only [BitVec.reduceToNat]; omega),
      read_past _ _ _ _ _ (by unfold Separate; simp only [BitVec.reduceToNat]; omega),d.mem,
      read_past _ _ _ _ _ (by unfold Separate; simp only [BitVec.reduceToNat]; omega),
      read_past _ _ _ _ _ (by unfold Separate; simp only [BitVec.reduceToNat]; omega)]
    exact word64_at _ _ _
  refine ⟨⟨p.pc,?_,?_,?_,?_,?_,idx,ls,fit,lpos,small⟩,?_,frV⟩
  · rw [p.sp]
    rfl
  · rw [kv 5 (by decide) (by decide),ku 5 (by decide) (by decide)]
    exact d.bp
  · rw [kv 3 (by decide) (by decide)]
    exact a.base
  · rw [kv 12 (by decide) (by decide)]
    exact a.nxt
  · rw [kv 14 (by decide) (by decide),ku 14 (by decide) (by decide)]
    exact d.r14
  · rw [kv 15 (by decide) (by decide),ku 15 (by decide) (by decide)]
    exact d.depth

theorem keepLocalK {m n : Ram} (f : Frame LoopKeep m n) (a : Addr)
    (lo : 0x123fec0 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x123fed8) : memLoad n a 64 = memLoad m a 64 :=
  f.load ⟨by omega,by omega,fun _ l u => by unfold LoopKeep; omega⟩

theorem parentKeepK {m n : Ram} (f : Frame LoopKeep m n) (c : BitVec 32) (small : c.toNat < 256) :
    parentOf n c = parentOf m c := by
  have ia : (BitVec.ofNat 64 (8296 * c.toNat) + 0x222af8).toNat = 8296 * c.toNat + 0x222af8 := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    simp only [BitVec.reduceToNat]
    omega
  unfold parentOf
  exact f.load ⟨by rw [ia]; omega,by rw [ia]; omega,fun p lo hi => by
    rw [ia] at lo hi
    unfold LoopKeep
    omega⟩

theorem levelRamKeepK {m0 m : Ram} (f : Frame LoopKeep m0 m) {pos : Addr} {L : Nat}
    (fit : L + 1 ≤ pos.toNat) (lpos : pos.toNat ≤ 0xff) (ls : L ≤ 60) :
    Frame LoopKeep m0 (levelRam m pos L) := by
  have bl : (bump L).toNat = L := by rw [bump,addr_nat (by omega)]
  have sa : (slashAddr pos L).toNat = pos.toNat - L + 0x6292ff := by
    unfold slashAddr
    rw [BitVec.toNat_add,BitVec.toNat_sub_of_le (by simp only [BitVec.le_def]; omega),bl]
    simp only [BitVec.reduceToNat]
    omega
  unfold levelRam
  exact LoopKeep.store (LoopKeep.store f _ _ (by intro p l u; rw [sa] at l u; unfold LoopKeep; omega)
    (by rw [sa]; omega)) _ _ (by intro p l u; unfold LoopKeep; simp only [BitVec.reduceToNat] at l u; omega) (by decide)

theorem KDone.keepK {c : BitVec 32} {pos : Addr} {k L : Nat} {m0 : Ram} {y w : View}
    (d : KDone c pos k L y w) (fr : Frame LoopKeep m0 y.ram) : Frame LoopKeep m0 w.ram := by
  rw [d.mem]
  exact LoopKeep.store (LoopKeep.store (LoopKeep.store fr _ _ (by intro p l u; unfold LoopKeep; simp only [BitVec.reduceToNat] at l u; omega)
    (by decide)) _ _ (by intro p l u; unfold LoopKeep; simp only [BitVec.reduceToNat] at l u; omega) (by decide)) _ _ (by intro p l u; unfold LoopKeep; simp only [BitVec.reduceToNat] at l u; omega)
    (by decide)

def LevelOutXK (m0 : Ram) (c : BitVec 32) (pos : Addr) (k L : Nat) (S P U : Addr) (z : View) : Prop :=
  (parentOf m0 c ≠ 0 → 2 ≤ k → L + 1 ≤ pos.toNat →
    LoopHead (parentOf m0 c) (pos - bump L - 1) (k-1) z ∧ Frame LoopKeep m0 z.ram) ∧
  (parentOf m0 c = 0 → L + 1 ≤ pos.toNat → TailAt (pos - bump L - 1) S P U z ∧
    Frame LoopKeep m0 z.ram) ∧
  (¬ L + 1 ≤ pos.toNat ∨ (parentOf m0 c ≠ 0 ∧ k = 1) →
    z.pc = 0x205000 ∧ z.regs[4] = 0x123feb0 ∧ z.regs[5] = 0x123ff10 ∧
    (z.regs[0] = 0xfffffffffffffffe ∨ z.regs[0] = 0xffffffffffffffea) ∧ Frame LoopKeep m0 z.ram)

theorem levelStepXK {c : BitVec 32} {pos : Addr} {k L : Nat} {m0 : Ram} {S P U : Addr}
    (small : c.toNat < 256)
    (lpos : pos.toNat ≤ 0xff) (k1 : 1 ≤ k) (k256 : k ≤ 256) (len : NameLen m0 (nameAddr c) L)
    (wsz : memLoad m0 0x123fed0 64 = S) (wpr : memLoad m0 0x123fec8 64 = P)
    (wus : memLoad m0 0x123fec0 64 = U) :
    ∃ n, ∀ y, LoopHead c pos k y → Frame LoopKeep m0 y.ram →
      SysTransition.History.Safe.Proof n y (LevelOutXK m0 c pos k L S P U) := by
  have ls : L ≤ 60 := len.1
  have bl : (bump L).toNat = L := by rw [bump,addr_nat (by omega)]
  by_cases fit : L + 1 ≤ pos.toNat
  · by_cases pz : parentOf m0 c = 0
    · refine ⟨8 + strnlenCost L + ((11 + PrepCopy.Bus.cost L) + 17),fun y h fr =>
        (headToDoneK h fr small len).bind fun w d => ?_⟩
      refine (doneToAfterK d fr small fit lpos ls).bind fun v hv => ?_
      obtain ⟨a,_,frv⟩ := hv
      refine (levelRoot a ((parentKeepK frv c small).trans pz)
        ((keepLocalK frv _ (by decide) (by decide)).trans wsz)
        ((keepLocalK frv _ (by decide) (by decide)).trans wpr)
        ((keepLocalK frv _ (by decide) (by decide)).trans wus)).weaken fun z t => ?_
      have tl : TailAt (pos - bump L - 1) S P U z := ⟨t.pc,t.sp,t.bp,t.size,t.user,t.proc,by
        rw [t.mem]; exact word64_at _ _ _⟩
      have tf : Frame LoopKeep m0 z.ram := by
        rw [t.mem]
        exact levelRamKeepK frv fit lpos ls
      exact ⟨fun pnz => absurd pz pnz,fun _ _ => ⟨tl,tf⟩,
        fun e => e.elim (fun nf => absurd fit nf) (fun q => absurd pz q.1)⟩
    · have pnz : parentOf m0 c ≠ 0 := pz
      by_cases one : k = 1
      · subst one
        refine ⟨8 + strnlenCost L + ((11 + PrepCopy.Bus.cost L) + 21),fun y h fr =>
          (headToDoneK h fr small len).bind fun w d => ?_⟩
        refine (doneToAfterK d fr small fit lpos ls).bind fun v hv => ?_
        obtain ⟨a,dep,frv⟩ := hv
        refine (levelDeep a dep (by rw [parentKeepK frv c small]; exact pnz)
          ((keepLocalK frv _ (by decide) (by decide)).trans wsz)
          ((keepLocalK frv _ (by decide) (by decide)).trans wpr)
          ((keepLocalK frv _ (by decide) (by decide)).trans wus)).weaken fun z t => ?_
        have tf : Frame LoopKeep m0 z.ram := by
          rw [t.mem]
          exact levelRamKeepK frv fit lpos ls
        exact ⟨fun _ two => absurd two (by omega),fun pz' => absurd pz' pnz,
          fun _ => ⟨t.pc,t.sp,t.bp,.inl t.value,tf⟩⟩
      · refine ⟨8 + strnlenCost L + ((11 + PrepCopy.Bus.cost L) + 14),fun y h fr =>
          (headToDoneK h fr small len).bind fun w d => ?_⟩
        refine (doneToAfterK d fr small fit lpos ls).bind fun v hv => ?_
        obtain ⟨a,dep,frv⟩ := hv
        refine (levelNextMem a dep (by omega) k256
          (by rw [parentKeepK frv c small]; exact pnz)).weaken fun z tt => ?_
        obtain ⟨t,tm⟩ := tt
        rw [parentKeepK frv c small] at t
        have tf : Frame LoopKeep m0 z.ram := by
          rw [tm]
          exact levelRamKeepK frv fit lpos ls
        exact ⟨fun _ _ _ => ⟨t,tf⟩,fun pz' => absurd pz' pnz,
          fun e => e.elim (fun nf => absurd fit nf) (fun q => absurd q.2 one)⟩
  · have nofitB : pos.toNat < (bump L + 1).toNat := by
      rw [BitVec.toNat_add,bl]
      simp only [BitVec.reduceToNat]
      omega
    refine ⟨8 + strnlenCost L + 13,fun y h fr => (headToDoneK h fr small len).bind fun w d => ?_⟩
    have frw := KDone.keepK d fr
    refine (levelNoFit c pos L d.pc d.rax d.sp d.bp d.r12 d.r14 d.bl nofitB
      ((keepLocalK frw _ (by decide) (by decide)).trans wsz)
      ((keepLocalK frw _ (by decide) (by decide)).trans wpr)
      ((keepLocalK frw _ (by decide) (by decide)).trans wus)).weaken fun z t => ?_
    obtain ⟨tpc,tsp,tbp,tax,_,_,_,tram⟩ := t
    have tf : Frame LoopKeep m0 z.ram := by
      rw [tram]
      exact frw
    exact ⟨fun _ _ f => absurd f fit,fun _ f => absurd f fit,fun _ => ⟨tpc,tsp,tbp,.inr tax,tf⟩⟩

def LoopEndK (m0 : Ram) (S P U : Addr) (z : View) : Prop :=
  (∃ np : Addr, np.toNat ≤ 0xff ∧ TailAt np S P U z ∧ Frame LoopKeep m0 z.ram) ∨
  (z.pc = 0x205000 ∧ z.regs[4] = 0x123feb0 ∧ z.regs[5] = 0x123ff10 ∧
    (z.regs[0] = 0xfffffffffffffffe ∨ z.regs[0] = 0xffffffffffffffea) ∧ Frame LoopKeep m0 z.ram)

theorem loopRunK (m0 : Ram) (S P U : Addr)
    (parents : ∀ c : BitVec 32, c.toNat < 256 → (parentOf m0 c).toNat < 256)
    (wsz : memLoad m0 0x123fed0 64 = S) (wpr : memLoad m0 0x123fec8 64 = P)
    (wus : memLoad m0 0x123fec0 64 = U) :
    ∀ k, 1 ≤ k → k ≤ 256 → ∀ (c : BitVec 32) (pos : Addr), c.toNat < 256 → pos.toNat ≤ 0xff →
      ∃ n, ∀ y, LoopHead c pos k y → Frame LoopKeep m0 y.ram →
        SysTransition.History.Safe.Proof n y (LoopEndK m0 S P U) := by
  intro k
  induction k with
  | zero => intro k1; omega
  | succ k ih =>
    intro k1 k256 c pos small lpos
    obtain ⟨L,len⟩ := nameLen_exists m0 (nameAddr c)
    have ls : L ≤ 60 := len.1
    obtain ⟨n1,run⟩ := levelStepXK (k := k+1) small lpos k1 k256 len wsz wpr wus
    by_cases fit : L + 1 ≤ pos.toNat
    · by_cases pz : parentOf m0 c = 0
      · refine ⟨n1 + 0,fun y h fr => (run y h fr).bind fun z hz => ?_⟩
        obtain ⟨tl,tf⟩ := hz.2.1 pz fit
        exact AvoidCert.done (.inl ⟨_,newposBound pos L fit lpos ls,tl,tf⟩)
      · by_cases zero : k = 0
        · subst zero
          refine ⟨n1 + 0,fun y h fr => (run y h fr).bind fun z hz => ?_⟩
          exact AvoidCert.done (.inr (hz.2.2 (.inr ⟨pz,rfl⟩)))
        · obtain ⟨n2,run2⟩ := ih (by omega) (by omega) (parentOf m0 c) (pos - bump L - 1)
            (parents c small) (newposBound pos L fit lpos ls)
          refine ⟨n1 + n2,fun y h fr => (run y h fr).bind fun z hz => ?_⟩
          obtain ⟨hh,hf⟩ := hz.1 pz (by omega) fit
          exact run2 z (by simpa using hh) hf
    · refine ⟨n1 + 0,fun y h fr => (run y h fr).bind fun z hz => ?_⟩
      exact AvoidCert.done (.inr (hz.2.2 (.inl fit)))

end Kernel.Proofs.Direct.SlotModel.ProcessRun
