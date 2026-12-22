import Kernel.Proofs.PrepMsrAction

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepMsr
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.GrubBoot PrepJoin
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 8192

structure Checkpoint (e : PlatformEnv) (hw : Hardware) (w : InitialWorld) (l : Loader)
    (orig : Ram) (start : GrubBoot.State) (pc : Addr) (r : Registers) (z : Stable)
    (s : GrubBoot.State) : Prop extends Ready e hw w l orig start pc r z s where
  flags : clearDirectionFlag (clearStatusFlags s.cpu.RFLAGS) =
    clearDirectionFlag (clearStatusFlags start.cpu.RFLAGS)

variable {e : PlatformEnv} {hw : Hardware} {w : InitialWorld} {l : Loader} {orig : Ram}
variable {start s t : GrubBoot.State} {pc next : Addr} {r : Registers} {z : Stable}
variable {op : Form} {f : Registers → Registers}
variable {n : Nat} {guard : Registers → Prop} {put : Cpu → Cpu}

namespace Checkpoint

theorem restored (cur : Checkpoint e hw w l orig start pc r z s) (hz : Canonical z)
    (res : PrepNmi.Restored false s t) (safe : PrepPlan.Safe w l orig t)
    (bd : PrepCert.Boundary e hw t.cpu) (ctx : PrepNmi.Context false t.cpu) :
    Checkpoint e hw w l orig start pc r z t :=
  ⟨⟨cur.toProgress.restored hz res safe ctx,bd⟩,by rw [res.flags]; exact cur.flags⟩

theorem setup (cur : Checkpoint e hw w l orig start pc r z s) (hz : Canonical z)
    (site : Setup pc next op f) (reg : Regular op) (a : Option AsyncSignal) (q : Sample)
    (pci : t.pci = s.pci) (bd : PrepCert.Boundary e hw t.cpu)
    (ok : PrepCert.Allowed (op.eval (PrepCert.project s.cpu) q).write)
    (book : residue t.cpu = op.book (PrepCert.erase (raiseCpuSignal a s.cpu)))
    (real : PrepCert.Realizes (raiseCpuSignal a s.cpu) t.cpu (op.eval (PrepCert.project s.cpu) q)) :
    Checkpoint e hw w l orig start next (f r) z t := by
  refine ⟨⟨cur.toProgress.setup hz site (site.site reg) a q book pci ok real,bd⟩,?_⟩
  change (fixedPart t.cpu).RFLAGS = _
  rw [real.fixed]
  rcases a with _ | (_ | _) <;> exact cur.flags

theorem control (cur : Checkpoint e hw w l orig start pc r z s) (hz : Canonical z)
    (site : Control pc n guard put) (args : guard r) (a : Option AsyncSignal)
    (clear : (raiseCpuSignal a s.cpu).Current_Event ≠ .NMI_Event) :
    ∃ t, PrepPlan.Move e hw a s t ∧ PrepPlan.Safe w l orig t ∧
      Checkpoint e hw w l orig start (pc + BitVec.ofNat 64 n) r (Control.update put z) t := by
  have raised := cur.boundary.raise a
  obtain ⟨edge,post⟩ := cur.toProgress.control hz site args (e := e) (hw := hw)
    a (raised.armed s.pci s.index clear) cur.boundary.code
  exact ⟨_,edge,post.safe,⟨post,site.boundary raised⟩,by rw [site.flags]; exact cur.flags⟩

end Checkpoint

end Kernel.Proofs.Direct.PrepMsr
