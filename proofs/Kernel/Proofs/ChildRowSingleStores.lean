import Kernel.Proofs.ChildRowSingleSpec
import Kernel.Proofs.ChildRowStore
import Kernel.Proofs.ChildKeepFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.PrepCopy
open Kernel.Proofs.Direct.ProcessPipeCall (AwayFromWrite countKeep storeWitness singleStore headOp countOp)
open Kernel.Proofs.Direct.SlotModel.PrepCopyPipe
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {t n : Nat} {p : Fin 16} {a c : PlatformState} {o : StepObs} {x : View}
  {m r : Ram} {D : Addr → Prop} {J : Addr → UInt8 → Prop} {pc : Addr} {op : Form}

omit [Kernel.Proofs.NetworkConfig] in
theorem countOfRows (fr : Frame ChildKeep.AllRows m r) (p : Fin 16) :
    Pipe.count r p = Pipe.count m p := by
  have := Pipe.count_nat p
  refine (ChildKeep.AllRows.frame fr p).load (a := Pipe.countAddr p) (n := 32)
    ⟨by omega,by omega,?_⟩
  intro q lo hi
  unfold Body Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem SingleStep.pre (fr : Frame ChildKeep.AllRows m r) (step : SingleStep r t a c o) :
    SingleStep m t a c o := by
  intro s atA atC q
  rw [← countOfRows fr q]
  exact step s atA atC q

omit [Kernel.Proofs.NetworkConfig] in
theorem SingleStep.frame (fr : Frame ChildKeep.AllRows a.cpu.external c.cpu.external) :
    SingleStep m t a c o := by
  rintro s rfl rfl q
  have keep := ChildKeep.AllRows.frame fr q
  have quiet := quietOfFrame (s := s) (t := t) keep
  refine ⟨keep.mono ?_,Nat.le_of_eq quiet.cnt,fun _ => ⟨quiet.cnt,quiet.hd⟩⟩
  intro d hd
  unfold Window at hd
  unfold Body Window
  have := Pipe.data_nat q
  omega

theorem SingleStep.pause (irq : SlotModel.Trap.Interruption w e sig t a c o) :
    SingleStep m t a c o :=
  .frame (SlotModel.FaultDispatch.AvoidTrap.pauseFrame
    (fun _ h => FsRun.Records.input (ChildKeep.AllRows.records h)) irq)

theorem SingleStep.silent (h : SlotModel.HighCert.TrapWitness D J w e sig t a c o x pc op)
    (skip : ∀ v, (op.eval x v).write = .none) : SingleStep m t a c o := by
  obtain ⟨_,_,_,pre,post⟩ := storeWitness h
  have zero : ((op.eval x (reading e sig op t a)).apply x).ram = x.ram := by
    change (op.eval x _).write.ram x.ram = _
    rw [skip]
    rfl
  rw [zero] at post
  exact .frame fun d hd =>
    (post d hd.records).trans (pre d hd.records).symm

omit [Kernel.Proofs.NetworkConfig] in
private theorem header {s : TraceStates} {d : Addr}
    (fr : Frame (AwayFromWrite d 4) (s t).cpu.external (s (t+1)).cpu.external)
    (lo : (Pipe.headAddr p).toNat ≤ d.toNat)
    (hi : d.toNat + 4 ≤ (Pipe.dataAddr p).toNat)
    (eq : word s p t 16 = (Pipe.count m p).toNat)
    (le : word s p (t+1) 16 ≤ word s p t 16) (q : Fin 16) :
    Frame (Window (Pipe.dataAddr q).toNat 4096) (s t).cpu.external (s (t+1)).cpu.external ∧
    word s q (t+1) 16 ≤ word s q t 16 ∧
    (word s q t 16 ≠ (Pipe.count m q).toNat →
      word s q (t+1) 16 = word s q t 16 ∧ word s q (t+1) 12 = word s q t 12) := by
  constructor
  · refine fr.mono ?_
    intro f hf
    have := Pipe.head_nat p
    have := Pipe.data_nat p
    have := Pipe.data_nat q
    unfold Window at hf
    unfold AwayFromWrite FsRun.Records Window
    rcases Nat.lt_or_ge q.val p.val with left | right <;> omega
  by_cases same : q = p
  · subst q
    exact ⟨le,fun ne => (ne eq).elim⟩
  have fixed := other fr lo (by omega) same
  exact ⟨Nat.le_of_eq fixed.cnt,fun _ => ⟨fixed.cnt,fixed.hd⟩⟩

theorem SingleStep.storeHead
    (h : SlotModel.HighCert.TrapWitness D J w e sig t a c o x 0x20265b headOp)
    (reg : x.regs[12] = Pipe.countAddr p) (ram : x.ram = m) :
    SingleStep m t a c o := by
  rintro s rfl rfl q
  obtain ⟨_,_,_,pre,post⟩ := storeWitness h
  have eval : ((headOp.eval x (reading e sig headOp t (s t))).apply x).ram =
      memStore x.ram (Pipe.headAddr p) (x.regs[0].setWidth 32) := by
    tame_regs [headOp,reg,Pipe.head_back]
  rw [eval] at post
  have := Pipe.head_nat p
  have := Pipe.data_nat p
  have := Pipe.count_nat p
  have fr := singleStore pre post (by omega)
  exact header (m := m) (s := s) (p := p) fr (by omega) (by omega)
    (by rw [countEq,countKeep pre,ram]) (Nat.le_of_eq (countOutside fr (by omega))) q

theorem SingleStep.storeCount
    (h : SlotModel.HighCert.TrapWitness D J w e sig t a c o x 0x202660 countOp)
    (reg : x.regs[12] = Pipe.countAddr p) (len : x.regs[3] = bump n)
    (ram : x.ram = memStore m (Pipe.headAddr p) (Pipe.newHead p n m))
    (le : n ≤ (Pipe.count m p).toNat) : SingleStep m t a c o := by
  rintro s rfl rfl q
  obtain ⟨_,_,_,pre,post⟩ := storeWitness h
  have eval : ((countOp.eval x (reading e sig countOp t (s t))).apply x).ram =
      memStore x.ram (Pipe.countAddr p) (Pipe.count x.ram p - x.regs[3].setWidth 32) := by
    tame_regs [countOp,subMem32,reg,Pipe.count]
    all_goals rfl
  rw [eval] at post
  have cnt : Pipe.count x.ram p = Pipe.count m p := by
    unfold Pipe.count
    rw [ram,read_past _ _ _ _ _ (Pipe.headerSep p)]
  have done := (countRetired (s := s) h reg len (by rw [cnt]; exact le)).2.2.2.2
  have := Pipe.head_nat p
  have := Pipe.data_nat p
  have := Pipe.count_nat p
  exact header (m := m) (s := s) (p := p) (singleStore pre post (by omega)) (by omega) (by omega)
    (by rw [countEq,countKeep pre,cnt]) (by rw [done.cnt]; exact Nat.sub_le _ _) q

end Kernel.Proofs.Direct.ChildRow
