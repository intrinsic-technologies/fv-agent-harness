import Kernel.Proofs.ProcessFileBytesVectorRun

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes.Vector
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.VectorIO (Env)
open SlotModel.VectorIO.Writev (Caller byteInvalid byteBegin)
open SlotModel.VectorIO.Writev.File (Chosen)
open SlotModel.DwordCompare.Write (filePos Resources)
open ProcessFiles.WriteLeaf (CheckedBlocks)
open ProcessView.Files (Inode Description File)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option backward.isDefEq.lazyWhnfCore true

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {i : Fin 16} {fd : Fin 32} {o : Description} {u : Inode}
    {t : Addr} {j desc : Nat}

theorem entry (he : EnvValid c6iMetalLayout e) (cover : CoveredPrefix e sig b j)
    (caller : Caller t 0x200cae (view (traceWith e sig b j)))
    (env : Env i t (view (traceWith e sig b j))) (deep : 0x1220070 ≤ t.toNat)
    (choice : Chosen i fd o (view (traceWith e sig b j)))
    (held : File (traceWith e sig b j) i desc o u)
    (blocks : CheckedBlocks (traceWith e sig b j).cpu.external)
    (ready : SlotModel.HighCert.Ready w e (traceWith e sig b j))
    (seg : SlotModel.Trap.Segments (traceWith e sig b j))
    (fs : FsRun.RuntimeTables w (traceWith e sig b j).cpu.external)
    (io : Resources (traceWith e sig b j).cpu.external)
    (kc : SysTransition.kernelCode (traceWith e sig b j).cpu.CS) :
    Resume.PrefixPlan e sig SlotModel.VectorIO.Writev.File.Prior j (traceWith e sig b j)
      (Answer (traceWith e sig b) j u.val
        (filePos (traceWith e sig b j).cpu.external o).toNat) := by
  by_cases small : (view (traceWith e sig b j)).regs[1].toNat ≤ 16
  rotate_left
  · obtain ⟨_,bad⟩ := byteInvalid (sig := sig) (j := j) he caller env
      (Nat.lt_of_not_ge small) ready seg kc
    apply (phase cover fs.boot.fs bad).weaken
    rintro l c ⟨_,_,_,kept,priv,pc,neg⟩
    have zero : bytes (view c).regs[0] = 0 := by unfold bytes; omega
    exact ⟨priv,pc,by rw [zero]; exact kept _ _⟩
  obtain ⟨_,startPlan⟩ :=
    Kernel.Proofs.ProcessFileBytesVectorReplay.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.File.start
      (sig := sig) (j := j) he caller env small ready seg fs io kc
  apply (phase cover fs.boot.fs startPlan).bind
  rintro l c ⟨actual,covL,fsL,kept,⟨tr,cp⟩,code,copied⟩
  subst c
  obtain ⟨_,beginPlan⟩ := byteBegin (sig := sig) (j := l) he env small tr.1 tr.2.1 cp code
  apply (phase covL fsL beginPlan).bind
  rintro m d ⟨actual,covM,fsM,tail,trail,kd,out⟩
  subst d
  have front := (kept u.val (filePos (traceWith e sig b j).cpu.external o).toNat).extend tail
  rcases out with ⟨ok,frame,r⟩ | ⟨ex,neg⟩
  · obtain ⟨fileD,blocksD,posD⟩ := stackOffset ready.world held blocks ((copied ok).frame.trans frame)
    exact loop he caller env small deep choice _ 0 m 0 rfl covM trail.1 trail.2.1 kd r fileD
      blocksD posD (by decide) front
  apply finish he caller covM fsM trail.1 trail.2.1 kd ex
  have zero : bytes (view (traceWith e sig b m)).regs[12] = 0 := by unfold bytes; omega
  rw [zero]
  exact front

end Kernel.Proofs.Direct.ProcessFileBytes.Vector
