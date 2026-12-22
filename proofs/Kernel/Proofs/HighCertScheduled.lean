import Kernel.Proofs.HighCertWitness

namespace Kernel.Proofs.Direct.HighCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i n : Nat}
variable {a b c d : PlatformState} {o r : StepObs} {x : View} {op : Form} {pc : Addr}
variable {D : Addr → Prop} {J : Addr → UInt8 → Prop} {Q : View → Prop} {I : Resume.Post}

theorem writeBoth {P : Addr → Prop} {m m' : Ram} (fr : Frame P m m') (d : Write) :
    Frame P (d.ram m) (d.ram m') := by
  cases d with
  | none => exact fr
  | store a v => exact fr.storeBoth a v

variable [Kernel.Proofs.NetworkConfig]

theorem Witness.result (h : Witness D J w e sig i b c o x pc op)
    (policy : Policy e sig (Trace D J w e sig) D I) (inv : I i b)
    (fr : Frame (Resume.StableByte w) x.ram b.cpu.external) :
    let y := (op.eval x (reading e sig op i b)).apply x
    I (i+1) c ∧ Matches D y (view c) ∧ Frame (Resume.StableByte w) y.ram c.cpu.external := by
  obtain ⟨t,issued,svc⟩ := h.bus
  obtain ⟨post,service⟩ := policy inv (.issue h)
  have stable : Frame (Resume.StableByte w) t.external.ram c.cpu.external :=
    svc.frame.mono (fun _ hp => hp.2)
  have hf := Support.frame h.ready.cpu.world stable (service issued.uniform.1.ram)
  have eq := issued.ram
  rw [(raised_fields (sig i) b).2.2.2.2.1] at eq
  rw [eq] at stable hf
  exact ⟨post,⟨Eq.trans (congrArg (·.RIP) svc.cpu) issued.raw.pc,
    Eq.trans (congrArg (·.GPR) svc.cpu) issued.raw.regs,
    Eq.trans (congrArg (·.RFLAGS) svc.cpu) issued.raw.flags,
    (writeBoth h.same.mem _).trans hf⟩,(writeBoth fr _).trans stable⟩

end Kernel.Proofs.Direct.HighCert
