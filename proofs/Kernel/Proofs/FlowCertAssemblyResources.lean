import Kernel.Proofs.DwordCompareWriteUser
import Kernel.Proofs.FsRunPidInterval
import Kernel.Proofs.FsRunTransition

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open ProcessRun (fieldAddr field_load lm)
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def LiveDirectories (x : PlatformState) : Prop :=
  ∀ v : Fin 16, Transport.live lm x v →
    (memLoad x.cpu.external (fieldAddr v 724) 32).toNat < 256

structure UserResources (w : InitialWorld) (x : PlatformState) : Prop where
  tables : FsRun.RuntimeTables w x.cpu.external
  io : SlotModel.DwordCompare.Write.Resources x.cpu.external
  root : WordAt x.cpu.external 0x20d010 0x1a00000
  dma : FlowCert.DmaBacked x.cpu.external
  cwd : LiveDirectories x
  brk : ∀ v : Fin 16, Transport.live lm x v → UserAlloc.BrkBounds x.cpu.external v

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k l : Nat} {i : Fin 16} {p : Addr}

theorem UserResources.transfer (h : UserResources w x)
    (tables : FsRun.RuntimeTables w y.cpu.external)
    (io : SlotModel.DwordCompare.Write.Resources y.cpu.external)
    (root : Frame (Direct.Window 0x20d010 8) x.cpu.external y.cpu.external)
    (dma : FlowCert.DmaBacked y.cpu.external)
    (cwd : ∀ v : Fin 16, Transport.live lm y v →
      (Transport.live lm x v ∧
        memLoad y.cpu.external (fieldAddr v 724) 32 = memLoad x.cpu.external (fieldAddr v 724) 32) ∨
      (memLoad y.cpu.external (fieldAddr v 724) 32).toNat < 256)
    (brk : ∀ v : Fin 16, Transport.live lm y v → UserAlloc.BrkBounds y.cpu.external v) :
    UserResources w y := by
  refine ⟨tables,io,h.root.frame root ?_,dma,?_,brk⟩
  · intro j hj
    unfold Direct.Window
    rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
    simp only [BitVec.reduceToNat]
    omega
  intro v live
  rcases cwd v live with ⟨old,eq⟩ | bound
  · rw [eq]
    exact h.cwd v old
  exact bound

theorem UserResources.words (h : UserResources w x) :
    UserMap.LayoutWords x.cpu.external ∧ WordAt x.cpu.external 0x20d010 0x1a00000 :=
  ⟨h.io.data,h.root⟩

theorem UserResources.directory (h : UserResources w x) (v : Fin 16)
    (run : ProcessRun.field x v lm.procStateOff = 1) :
    (memLoad x.cpu.external (fieldAddr v 724) 32).toNat < 256 :=
  h.cwd v (.inl run)

def ResourceBytes (p : Addr) : Prop :=
  Direct.Window 0x20d010 8 p ∨ ∃ v : Fin 16,
    Direct.Window (0x20d210 + 912*v.val + 688) 4 p ∨
    Direct.Window (0x20d210 + 912*v.val + 724) 4 p ∨ UserAlloc.brkArea v p

theorem ResourceBytes.records (hp : ResourceBytes p) : FsRun.Records p := by
  unfold FsRun.Records
  unfold ResourceBytes UserAlloc.brkArea Direct.Window at hp
  rcases hp with hp | ⟨v,hp⟩ <;> omega

theorem UserResources.keep (h : UserResources w x)
    (tables : FsRun.RuntimeTables w y.cpu.external)
    (back : SlotModel.DwordCompare.Write.Resources y.cpu.external ∧
      FlowCert.DmaBacked y.cpu.external)
    (fr : Frame ResourceBytes x.cpu.external y.cpu.external) :
    UserResources w y := by
  have prior (v : Fin 16) (live : Transport.live lm y v) : Transport.live lm x v := by
    have state : memLoad y.cpu.external (fieldAddr v 688) 32 =
        memLoad x.cpu.external (fieldAddr v 688) 32 := by
      apply fr.load
      unfold Inside
      rw [ProcessRun.field_nat v (by decide)]
      exact ⟨by omega,by omega,fun _ lo hi => .inr ⟨v,.inl ⟨lo,hi⟩⟩⟩
    have eq : Transport.procField lm y v lm.procStateOff =
        Transport.procField lm x v lm.procStateOff :=
      UInt32.toBitVec_inj.mp ((field_load y v (off := 688) (by decide)).symm.trans
        (state.trans (field_load x v (by decide))))
    unfold Transport.live at live
    rw [eq] at live
    exact live
  refine h.transfer tables back.1 (fr.mono fun _ => .inl) back.2 ?_ fun v live =>
    (h.brk v (prior v live)).frame (fr.mono fun _ hp => .inr ⟨v,.inr (.inr hp)⟩)
  intro v live
  refine .inl ⟨prior v live,?_⟩
  apply fr.load
  unfold Inside
  rw [ProcessRun.field_nat v (by decide)]
  exact ⟨by omega,by omega,fun _ lo hi => .inr ⟨v,.inr (.inl ⟨lo,hi⟩)⟩⟩

variable [Kernel.Proofs.NetworkConfig]

theorem UserResources.user (h : UserResources w x)
    (path : Span e sig (UserRun.UserEdge w e sig b i) k x l y)
    (out : User w e sig b l y i) : UserResources w y := by
  have dma := path.fold (fun _ z => FlowCert.DmaBacked z.cpu.external) h.dma
    (fun _ _ _ _ prev edge step => step.dma edge prev)
  apply h.keep (h.tables.user_interval path).1 ⟨h.io.userSpan path out,dma⟩
  exact path.fold (fun _ z => Frame ResourceBytes x.cpu.external z.cpu.external) (.refl _)
    (fun _ _ _ _ prev _ step => prev.trans (step.frame.mono fun _ hp => hp.records.user_stable i))

end Kernel.Proofs.Direct.Assembly.Slice
