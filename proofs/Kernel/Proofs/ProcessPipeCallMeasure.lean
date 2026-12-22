import Kernel.Proofs.ProcessPipeCallSegmentFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.PrepCopy Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.ProcessRings (Lower head)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {t n : Nat} {a c : PlatformState} {o : StepObs} {m : Ram}
  {x : View} {pc : Addr} {op : Form} {p : Fin 16}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop}

def Measured (p : Fin 16) (n : Nat) (m : Ram) : Check := fun t a c _ =>
  ∀ s : TraceStates, s t = a → s (t+1) = c → ∀ q, row q = p →
    ProcessView.Rings.count s (t+1) q = ProcessView.Rings.count s t q ∨
    (ProcessView.Rings.count s t q = (Pipe.count m p).toNat ∧
      head s t q = (Pipe.newHead p n m).toNat ∧ Lower s t q n)

theorem Measured.pause (irq : Trap.Interruption w e sig t a c o) :
    Measured p n m t a c o := by
  rintro s rfl rfl q _
  exact .inl (pauseQuiet irq q).cnt

theorem Measured.silent (h : SlotModel.HighCert.TrapWitness D J w e sig t a c o x pc op)
    (skip : ∀ v, (op.eval x v).write = .none) : Measured p n m t a c o := by
  rintro s rfl rfl q _
  obtain ⟨_,_,_,pre,post⟩ := storeWitness h
  have zero : ((op.eval x (reading e sig op t (s t))).apply x).ram = x.ram := by
    change (op.eval x _).write.ram x.ram = _
    rw [skip]
    rfl
  rw [zero] at post
  left
  rw [countEq,countEq,countKeep post,countKeep pre]

theorem Measured.storeHead (h : SlotModel.HighCert.TrapWitness D J w e sig t a c o x 0x20265b headOp)
    (reg : x.regs[12] = Pipe.countAddr p) : Measured p n m t a c o := by
  rintro s rfl rfl q rfl
  obtain ⟨_,_,_,pre,post⟩ := storeWitness h
  have eval : ((headOp.eval x (reading e sig headOp t (s t))).apply x).ram =
      memStore x.ram (Pipe.headAddr (row q)) (x.regs[0].setWidth 32) := by
    tame_regs [headOp,reg,Pipe.head_back]
  rw [eval] at post
  left
  rw [countEq,countEq,countKeep post,countKeep pre]
  unfold Pipe.count
  rw [read_past _ _ _ _ _ (Pipe.headerSep (row q))]

theorem Measured.storeCount (h : SlotModel.HighCert.TrapWitness D J w e sig t a c o x 0x202660 countOp)
    (reg : x.regs[12] = Pipe.countAddr p) (len : x.regs[3] = bump n)
    (ram : x.ram = memStore m (Pipe.headAddr p) (Pipe.newHead p n m))
    (le : n ≤ (Pipe.count m p).toNat) : Measured p n m t a c o := by
  rintro s rfl rfl q rfl
  obtain ⟨_,_,_,pre,_⟩ := storeWitness h
  have cnt : Pipe.count x.ram (row q) = Pipe.count m (row q) := by
    unfold Pipe.count
    rw [ram,read_past _ _ _ _ _ (Pipe.headerSep (row q))]
  refine .inr ⟨?_,?_,(countRetired (s := s) (p := q) h reg len (by rw [cnt]; exact le)).2.2.2.2⟩
  · rw [countEq,countKeep pre,cnt]
  unfold head
  rw [headEq,headKeep pre,ram]
  unfold Pipe.head
  rw [read_back _ _ _ (by decide) (by decide)]

end Kernel.Proofs.Direct.ProcessPipeCall
