import Kernel.Proofs.ProcessFilesWriteCount

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
set_option maxHeartbeats 3000000 in
keep_read SlotModel.DwordCompare.Write.chooseP
end Kernel.Proofs.Direct.SlotModel.SysTransition

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
set_option maxHeartbeats 3000000 in
tamexd_read SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.chooseP
end Kernel.Proofs.Direct.SlotModel.StackCopy

namespace Kernel.Proofs.Direct.SlotModel.HighCert
set_option maxHeartbeats 3000000 in
tames_read SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.chooseP
end Kernel.Proofs.Direct.SlotModel.HighCert

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct.SlotModel.SysTransition (NonRow PhysKeep)
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

variable {w : InitialWorld} {i : Fin 16} {x z : View} {s ret : Addr}

theorem LowReturn.noRetry (ans : LowReturn x i s ret z) :
    z.regs[0] ≠ 0xfffffffffffffff5 := by
  cases ans with
  | stop v val q =>
    rw [q.toReturned.abi.ax]
    rcases val with rfl | rfl | rfl | rfl <;> decide
  | fail _ q =>
    rw [q.out.ax]
    decide
  | pipe _ _ _ _ _ _ q =>
    rw [q.out.ax]
    exact RamfsWrite.CountOrFull.noRetry (.inl (sizeBound x))

def Counted (w : InitialWorld) (x : View) (i : Fin 16) (s ret : Addr) (z : View) : Prop :=
  LowReturn x i s ret z ∨ ∃ k v, Written w x i s ret k v z ∧ RamfsWrite.CountOrFull v

theorem Counted.raw (ans : Counted w x i s ret z) : RawPost w x i s ret z := by
  rcases ans with r | ⟨k,v,out,_⟩
  · exact .inl r
  exact .inr ⟨k,v,out⟩

theorem Counted.noRetry (ans : Counted w x i s ret z) :
    z.regs[0] ≠ 0xfffffffffffffff5 := by
  rcases ans with r | ⟨k,v,out,bound⟩
  · exact r.noRetry
  rw [out.out.ax]
  exact bound.noRetry

theorem countedS {C : Prop} (hw : valid w) (Ci : C → i ≠ 0) (src : Source w i s ret x) :
    ∃ n, 0 < n ∧ HighCert.ATrackS w C (NonRow PhysKeep) (fun _ => False) (HighCopy.PoolLog w) n x
      (Counted w x i s ret) := by
  suffices ∃ n, HighCert.ATrackS w C (NonRow PhysKeep) (fun _ => False) (HighCopy.PoolLog w) n x
      (Counted w x i s ret) by
    obtain ⟨n,t⟩ := this
    exact ⟨n,ATrackTP.pos (HighCert.ATrackS.toP t)
      (fun a => RawPost.not_entry src a.raw),t⟩
  rcases StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.chooseP
    hw Ci src.toInput src.tables with ⟨n,low⟩ | ⟨k,reg,n,run⟩
  · exact ⟨n,low.weaken fun _ q => .inl q⟩
  obtain ⟨m,v,_,bounded,call⟩ :=
    StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.RamfsWrite.fileCountX hw C src k reg
  refine ⟨n+(m+(checkCost v+4)),HighCert.ATrackS.mono (K := PhysKeep)
    (HighCert.ATrackS.bind (k := m+(checkCost v+4)) run ?_) (fun _ hp => hp.1)⟩
  intro y e
  refine (call y e).bind ?_
  intro z q
  refine HighCert.ATrackS.weaken
    (StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.FileEntry.finishExitP e src reg q) ?_
  exact fun _ out => .inr ⟨k,v,out,bounded⟩

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
