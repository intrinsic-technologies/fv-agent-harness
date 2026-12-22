import Kernel.Proofs.RxPostSelect
import Kernel.Proofs.Memory

namespace Kernel.Proofs.Direct.RxPost
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Guarantees
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

openEnaInternals

inductive Origin (cfg : Ena.Config) (d : Ena.Device) (arrived : Prop) (rx : Option IoQueue) :
    DmaCause → Addr → Prop where
  | scratch {pos id off : Nat} (pub : Published d pos id) (short : off < 2048) :
      Origin cfg d arrived rx (.bufferOnly pos id)
        (BitVec.ofNat 64 (cfg.dmaBase + 0x10000 + id * 2048 + off))
  | payload {pos id off : Nat} (pub : Published d pos id) (short : off < 2048)
      (ok : arrived) :
      Origin cfg d arrived rx (.payload pos id)
        (BitVec.ofNat 64 (cfg.dmaBase + 0x10000 + id * 2048 + off))
  | completion {pos id producer off : Nat} (pub : Published d pos id) (short : off < 16)
      (advance : ∃ q q', d.rx = some q ∧ rx = some q' ∧
        q.head ≤ producer ∧ producer < q'.head ∧ producer < q.posted)
      (ok : arrived) :
      Origin cfg d arrived rx (.rxCq pos id producer)
        (BitVec.ofNat 64 (cfg.dmaBase + 0x5000 + producer % 256 * 16 + off))

variable {cfg : Ena.Config} {m : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {d x : Ena.Device}
  {P Q : Prop} {c : DmaCause} {a : Addr} {q : IoQueue} {rx : Option IoQueue}

theorem Origin.map (h : Origin cfg d P rx c a) (f : P → Q) :
    Origin cfg d Q rx c a := by
  cases h with
  | scratch p b => exact .scratch p b
  | payload p b hp => exact .payload p b (f hp)
  | completion p b adv hp => exact .completion p b adv (f hp)

theorem Origin.advance (h : Origin cfg d P rx c a) (hq : rx = some q) :
    Origin cfg d P (some {q with head := q.head + 1}) c a := by
  cases h with
  | scratch p b => exact .scratch p b
  | payload p b hp => exact .payload p b hp
  | completion p b adv hp =>
    obtain ⟨q₀,q',old,new,lo,hi,post⟩ := adv
    obtain rfl := Option.some.inj (new.symm.trans hq)
    exact .completion p b ⟨_,_,old,rfl,lo,Nat.lt_succ_of_lt hi,post⟩ hp

private structure Stores (R : DmaCause → Addr → Prop) (x : Ena.Device)
    (s : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop where
  nic : s.nic = x
  log : ∀ wr ∈ s.journalRev, R wr.cause wr.addr

namespace Stores

variable {R : DmaCause → Addr → Prop}

private theorem byte (h : Stores R x s) (atByte : Nat) (v : UInt8) (c : DmaCause)
    (allow : R c (BitVec.ofNat 64 atByte)) : Stores R x (putByte s atByte v c) := by
  dsimp only [putByte]
  split
  · refine ⟨h.nic,?_⟩
    intro wr mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact allow
    · exact h.log _ old
  · exact h

private theorem scalar (h : Stores R x s) (addr len val : Nat) (c : DmaCause)
    (allow : ∀ j < len, R c (BitVec.ofNat 64 (addr+j))) :
    Stores R x (putField s addr len val c) := by
  unfold putField
  apply List.foldlRecOn (motive := Stores R x) _ _ h
  intro y prev i hi
  exact prev.byte _ _ _ (allow i (List.mem_range.mp hi))

private theorem bytes (h : Stores R x s) (addr : Nat) (b : ByteArray) (c : DmaCause)
    (allow : ∀ j < b.size, R c (BitVec.ofNat 64 (addr+j))) :
    Stores R x (putBytes s addr b c) := by
  unfold putBytes
  apply List.foldlRecOn (motive := Stores R x) _ _ h
  intro y prev i hi
  exact prev.byte _ _ _ (allow i (List.mem_range.mp hi))

end Stores

theorem Programmed.finish (s : Kernel.Proofs.Checked.Ena.Step cfg m) (h : Programmed s.nic) (i : Ena.Input) :
    Programmed (finishRx s i).nic := by
  simp only [finishRx]
  split
  · rename_i c q _ hq
    split
    · let v := withCtrl s {s.nic.ctrl with
        pendingRx := s.nic.ctrl.rxBacklog.head?, rxBacklog := s.nic.ctrl.rxBacklog.drop 1}
      have advance (t : Kernel.Proofs.Checked.Ena.Step cfg m) (ht : Stores (fun _ _ => True) v.nic t) :
          Programmed (withQueue t false {q with head := q.head + 1}).nic := by
        refine ⟨?_,?_⟩
        · change Wires t.nic.ctrl.rxPool
          rw [ht.nic]
          exact h.wires
        · intro z eq
          obtain rfl := Option.some.inj (show some {q with head := q.head + 1} = some z from eq)
          exact h.queue q hq
      dsimp only [writeRxCq]
      apply advance
      iterate 7 apply Stores.scalar
      · exact ⟨rfl,fun _ _ => trivial⟩
      all_goals exact fun _ _ => trivial
    · exact h
  · exact h

inductive Tag (d : Ena.Device) (arrived : Prop) : DmaCause → Prop where
  | scratch {pos id : Nat} (present : d.rxPoolHasId id = true) : Tag d arrived (.bufferOnly pos id)
  | payload {pos id : Nat} (present : d.rxPoolHasId id = true) (ok : arrived) :
      Tag d arrived (.payload pos id)
  | completion {pos id producer : Nat} (ok : arrived) : Tag d arrived (.rxCq pos id producer)

structure Evidence (cfg : Ena.Config) (d : Ena.Device) (P : Prop) (rx : Option IoQueue)
    (c : DmaCause) (a : Addr) : Prop where
  tag : Tag d P c
  origin : Targets cfg d → Origin cfg d P rx c a

theorem Evidence.map (h : Evidence cfg d P rx c a) (f : P → Q) : Evidence cfg d Q rx c a := by
  refine ⟨?_,fun valid => (h.origin valid).map f⟩
  cases h.tag with
  | scratch hit => exact .scratch hit
  | payload hit ok => exact .payload hit (f ok)
  | completion ok => exact .completion (f ok)

theorem Evidence.advance (h : Evidence cfg d P rx c a) (hq : rx = some q) :
    Evidence cfg d P (some {q with head := q.head + 1}) c a :=
  ⟨h.tag,fun valid => (h.origin valid).advance hq⟩

structure Seen (d : Ena.Device) (P : Prop) (s : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop where
  pool : Pool d s.nic
  log : ∀ wr ∈ s.journalRev, Evidence cfg d P s.nic.rx wr.cause wr.addr

namespace Seen

theorem init : Seen d P (start cfg d m) := ⟨.refl d,by intro wr h; contradiction⟩

theorem map (h : Seen d P s) (f : P → Q) : Seen d Q s :=
  ⟨h.pool,fun wr hw => (h.log wr hw).map f⟩

theorem control (h : Seen d P s) (ctrl : ControllerState)
    (sub : ctrl.rxPool ⊆ s.nic.ctrl.rxPool)
    (old : (s.nic.ctrl.pendingRx.toList ++ s.nic.ctrl.rxBacklog) ⊆
      (ctrl.pendingRx.toList ++ ctrl.rxBacklog)) : Seen d P (withCtrl s ctrl) :=
  ⟨⟨fun _ h' => h.pool.subset (sub h'),fun _ h' => old (h.pool.pending h'),h.pool.queue⟩,h.log⟩

theorem bytes (h : Seen d P s) (addr : Nat) (b : ByteArray) (c : DmaCause)
    (allow : ∀ j < b.size, Evidence cfg d P s.nic.rx c (BitVec.ofNat 64 (addr+j))) :
    (putBytes s addr b c).nic = s.nic ∧ Seen d P (putBytes s addr b c) := by
  have out := Stores.bytes (x := s.nic) ⟨rfl,h.log⟩ addr b c allow
  refine ⟨out.nic,?_,?_⟩
  · rw [out.nic]
    exact h.pool
  · rw [out.nic]
    exact out.log

private theorem finish {q' : IoQueue} (start : Pool d x)
    (adv : ∃ q₀, d.rx = some q₀ ∧ q₀.posted = q'.posted ∧ q₀.head ≤ q'.head ∧
      q₀.cqBase = q'.cqBase ∧ q₀.depth = q'.depth)
    (h : Stores (Evidence cfg d P (some q')) x s) :
    Seen d P (withQueue s false q') := by
  have before : Pool d s.nic := by rw [h.nic]; exact start
  refine ⟨⟨before.subset,before.pending,?_⟩,h.log⟩
  intro q eq
  obtain rfl := Option.some.inj (show some q' = some q from eq)
  exact adv

theorem completion (h : Seen d P s) (q : IoQueue) (c : RxCompletion)
    (hq : s.nic.rx = some q) (post : q.head < q.posted)
    (valid : Targets cfg d → q.cqBase = cfg.dmaBase + 0x5000 ∧ q.depth = 256 ∧
      Published d c.position c.id) (ok : P) : Seen d P (writeRxCq s q c) := by
  obtain ⟨q₀,old,posted,lo,cq,sz⟩ := h.pool.queue q hq
  let q' : IoQueue := {q with head := q.head + 1}
  have adv : q₀.head ≤ q'.head := Nat.le_succ_of_le lo
  have stores : Stores (Evidence cfg d P (some q')) s.nic s :=
    ⟨rfl,fun wr hw => (h.log wr hw).advance hq⟩
  have bound : q.head < q₀.posted := by rw [posted]; exact post
  dsimp only [writeRxCq,ringEntry]
  apply finish (q' := q') h.pool ⟨q₀,old,posted,adv,cq,sz⟩
  iterate 7 apply Stores.scalar
  · exact stores
  all_goals
    intro j hj
    refine ⟨.completion ok,?_⟩
    intro targets
    obtain ⟨base,depth,pub⟩ := valid targets
    rw [base,depth]
    try rw [Nat.add_assoc (cfg.dmaBase + 0x5000 + q.head % 256 * 16)]
    exact .completion pub (by omega) ⟨q₀,q',old,rfl,lo,Nat.lt_succ_self _,bound⟩ ok

end Seen

end Kernel.Proofs.Direct.RxPost
