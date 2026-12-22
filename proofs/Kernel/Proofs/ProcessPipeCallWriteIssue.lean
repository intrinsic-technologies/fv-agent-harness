import Kernel.Proofs.ProcessPipeCallWriteCode

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.PrepCopy Kernel.Proofs.Direct.ProcessPipeCall
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {K D : Addr → Prop} {J : Addr → UInt8 → Prop} {x : View} {n i k t : Nat} {p : Fin 16}
  {pc : Addr} {op : Form} {Q : View → Prop} {m : Ram} {a c : PlatformState} {o : StepObs}

theorem WriteEffect.cell (h : HighCert.TrapWitness D J w e sig t a c o x 0x2028a2 op)
    (lt : i < n) (written : Pipe.WriteBytes p m i x.ram)
    (set : ∀ v, ((op.eval x v).apply x).ram =
      memStore x.ram (tailAt m p i) (memLoad x.ram (Pipe.scratch i) 8)) :
    WriteEffect p n m t a c o := by
  obtain ⟨_,_,_,pre,post⟩ := storeWitness h
  rw [set] at post
  exact .put h.ready.core.priv (h.same.pc.trans h.ip) lt written pre post

theorem WriteEffect.publish (h : HighCert.TrapWitness D J w e sig t a c o x 0x2028b4 op)
    (written : Pipe.WriteBytes p m n x.ram) (reg : x.regs[0] = Pipe.countAddr p)
    (set : ∀ v, ((op.eval x v).apply x).ram = Pipe.writeRam p n m x.ram) :
    WriteEffect p n m t a c o := by
  obtain ⟨_,_,_,pre,post⟩ := storeWitness h
  rw [set] at post
  have regs : a.cpu.GPR = x.regs := h.same.regs
  exact .raise h.ready.core.priv (h.same.pc.trans h.ip) (by rw [regs,reg]) written pre post

theorem WriteCode.branch {cc : BitVec 4} {d : BitVec 8}
    (site : SlotModel.Site pc (Form.jcc cc d)) (tame : StackCopy.Tame pc (Form.jcc cc d))
    (rx : StackCopy.awayEntries pc = true) (away : pc ≠ 0x20265b)
    (target fall : Addr) (hd : pc+2+d.signExtend 64 = target) (hf : pc+2 = fall)
    (low : target.toNat < 2^30) (ip : x.pc = pc)
    (cont : WriteCode w C K D J e sig p n m k
      {x with pc := if condHolds cc (StatusFlags.ofRFLAGS x.flags) then target else fall} Q) :
    WriteCode w C K D J e sig p n m (k+1) x Q := by
  refine WriteCode.silent site ip ?_ tame rx away (fun _ => rfl) (fun _ => ?_)
  · change _ → (x.pc + 2 + d.signExtend 64).toNat < 2^30
    rw [ip,hd]
    exact fun _ => low
  change WriteCode w C K D J e sig p n m k
    {x with pc := if condHolds cc (StatusFlags.ofRFLAGS x.flags) then
      (x.pc + 2 + d.signExtend 64) else (x.pc+2)} Q
  rw [ip,hd,hf]
  exact cont

end Kernel.Proofs.Direct.SlotModel.SysTransition
