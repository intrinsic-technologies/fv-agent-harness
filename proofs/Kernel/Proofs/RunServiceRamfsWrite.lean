import Kernel.Proofs.RunServiceRamfsWriteBody
import Kernel.Proofs.SysTransitionWriteParkReturn

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {i : Fin 16} {K : Addr → Prop}

theorem fileStart {x y : View} {s ret : Addr} {k : Fin 128} (src : DwordCompare.Write.Source w i s ret x)
    (reg : DwordCompare.Write.Regular x i k) (entry : DwordCompare.Write.FileEntry x i s ret k y) :
    Start w (s-64) (DwordCompare.Write.fileIndex x k) x.ram
      (DwordCompare.Write.filePos x.ram k) (DwordCompare.Write.size x) y := by
  obtain ⟨st,sp,fetch,limit⟩ := entry.caller src
  exact ⟨entry.pc,st,sp,fetch,reg.bound,reg.key,entry.index,entry.offset,entry.len,
    entry.buf,limit,entry.state src,entry.meta src.area⟩

theorem fileTracks (hw : valid w) (safe : Away w K) (C : Prop)
    {x : View} {s ret : Addr} (src : DwordCompare.Write.Source w i s ret x)
    (k : Fin 128) (reg : DwordCompare.Write.Regular x i k) :
    ∃ n v, 0 < n ∧ ∀ y, DwordCompare.Write.FileEntry x i s ret k y →
      Track w C K n y (ColdGuardWrite.Exit w y (s-64) (DwordCompare.Write.fileIndex x k) v) := by
  obtain ⟨n,v,pos,run⟩ := innerWrite hw safe C (s-64) (DwordCompare.Write.fileIndex x k) x.ram
    (DwordCompare.Write.filePos x.ram k) (DwordCompare.Write.size x)
  exact ⟨n,v,pos,fun y e => run y (fileStart src reg e)⟩

end Kernel.Proofs.Direct.SlotModel.RamfsWrite
