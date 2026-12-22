import Kernel.Proofs.ProcessPipeVectorFileLog
import Kernel.Proofs.ProcessFilesWriteLeafTrap
import Kernel.Proofs.ProcessPipeCall
import Kernel.Proofs.FamilyVectorIOWriteTop

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.File
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber)
open Kernel.Proofs.KernelObjects.Ramfs (ofKind)
open Kernel.Proofs.Direct.ProcessFiles.WriteLeaf (Result Report Body)
open Kernel.Proofs.Direct.ProcessPipeCall (fields)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {d : Fin 32} {o : Fin 128} {x y : View} {a : PlatformState} {s ret : Addr} {j : Nat}

structure Chosen (i : Fin 16) (d : Fin 32) (o : Fin 128) (x : View) : Prop where
  fd : x.regs[6] = bump d.val
  slot : slotNumber x.ram i d = o.val + 1
  kind : ofKind x.ram o.val = 1 ∨ ofKind x.ram o.val = 2

theorem Chosen.move (h : Chosen i d o x) (chan : Direct.FsRun.SameChannels x.ram y.ram)
    (fd : y.regs[6] = x.regs[6]) : Chosen i d o y := by
  have kind : ofKind y.ram o.val = ofKind x.ram o.val := by
    apply BitVec.eq_of_toNat_eq
    rw [(fields y.ram o).1,← chan.kind o,← (fields x.ram o).1]
  refine ⟨fd.trans h.fd,?_,by rw [kind]; exact h.kind⟩
  rw [Direct.FsRun.slot_read,Direct.FsRun.fd_low,← chan.fd,← Direct.FsRun.fd_low,
    ← Direct.FsRun.slot_read]
  exact h.slot

def Scalar (v : Addr) : Prop := v.msb = true ∨ v.toNat ≤ 4096

theorem scalar {Q : ProcessFiles.WriteLeaf.Report} (r : Result w x i s ret o Q y) :
    Scalar y.regs[0] := by
  cases r with
  | denied h => rw [h.ax]; exact .inl (by decide)
  | fault _ h => rw [h.out.ax]; exact .inl (by decide)
  | file h count _ _ _ _ =>
    rw [h.out.ax]
    rcases count with small | rfl
    · exact .inr small
    exact .inl (by decide)

variable {acc v : Addr} {k : Nat}

theorem Scalar.ne (h : Scalar v) : v ≠ kBlock := by
  rintro rfl
  exact (by unfold Scalar; decide : ¬ Scalar kBlock) h

theorem accSmall (bound : acc.toNat ≤ k * 4096) (cap : k ≤ 16) : acc ≠ kBlock := by
  intro eq
  rw [eq] at bound
  change 4611686018427387904 ≤ k * 4096 at bound
  omega

theorem advance (h : Scalar v) (pos : v.msb = false)
    (bound : acc.toNat ≤ k * 4096) (cap : k < 16) :
    (acc + v).toNat ≤ (k+1) * 4096 := by
  have small := Or.resolve_left h (by rw [pos]; decide)
  rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]
  omega

theorem failed (h : Scalar v) (bound : acc.toNat ≤ k * 4096) (cap : k ≤ 16) :
    pick acc v ≠ kBlock := by
  unfold pick
  split
  · exact h.ne
  exact accSmall bound cap

abbrev Prior := ProcessFiles.Prior (fun _ _ _ _ => True)

variable [Kernel.Proofs.NetworkConfig]

theorem inner {Q : Report} (he : EnvValid c6iMetalLayout e) (chosen : Chosen i d o (view a))
    (src : DwordCompare.Write.Source w i s ret (view a))
    (ready : HighCert.Ready w e a) (seg : Trap.Segments a)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS)
    (supply : Body w (i ≠ 0) i s ret (view a) o Q) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig Prior n j a (fun _ c =>
      (HighCert.TrapResult NoDev w e a (DwordCompare.Write.RawPost w (view a) i s ret) c ∧
      Direct.SysTransition.kernelCode c.cpu.CS) ∧ Scalar (view c).regs[0] ∧
        HighCert.TrapResult NoDev w e a (Result w (view a) i s ret o Q) c) := by
  obtain ⟨n,pos,body⟩ := SysTransition.Files.selectedWriteTrapPlan
    (C := i ≠ 0) (sig := sig) (k := j) he ready.world id src ready seg kc
    chosen.fd chosen.slot chosen.kind supply
  refine ⟨n,pos,(Resume.PlanCost.map body (Q := Prior) fun _ _ _ _ _ hit =>
    ⟨trivial,hit.1.1.1.1.priv.1,hit.2⟩).weaken ?_⟩
  rintro _ c ⟨⟨rd,sg,kept,data,cache,back,z,res,rel,fr⟩,code⟩
  refine ⟨⟨⟨rd,sg,kept,data,cache,back,z,res.raw,rel,fr⟩,code⟩,?_,
    ⟨rd,sg,kept,data,cache,back,z,res,rel,fr⟩⟩
  rw [rel.regs]
  exact scalar res

end Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.File
