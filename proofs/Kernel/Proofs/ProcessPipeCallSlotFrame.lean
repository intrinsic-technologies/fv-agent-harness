import Kernel.Proofs.SysTransitionWriteParkReturn
import Kernel.Proofs.UserImageRunActual
import Kernel.Proofs.UserStateRegion

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {w : InitialWorld} {e : PlatformEnv}
  {a c : PlatformState} {sp ret : Addr} {i : Fin 16}
  {x y : View} {D : Addr → Prop}

section
open SlotModel.DwordCompare.Write Kernel.Proofs.KernelObjects.Ramfs

omit [Kernel.Proofs.NetworkConfig] in
theorem writeReads (src : Source w i sp ret x) (res : RawPost w x i sp ret y) (v : Fin 16) :
    Frame (UserState.Reads v) x.ram y.ram := by
  have lo := src.area.lo
  have hi := src.area.hi
  have l16 := src.area.lower
  have l64 := src.area.deepBase src.deep
  have a80 : (sp+80).toNat = sp.toNat + 80 := addr_sum sp 80 (by omega)
  have kb : kbuf.toNat = 0x629980 := rfl
  have cb := countBound x.regs[1]
  rcases res with low | ⟨k,val,wr⟩
  · cases low with
    | stop _ _ q =>
      refine q.frame.mono fun r hr => ?_
      have := hr.bounds
      simp only [Window]
      omega
    | fail _ q =>
      refine q.frame.mono fun r hr => ?_
      have := hr.bounds
      simp only [spill,Window]
      omega
    | pipe p _ _ _ _ _ q =>
      have dn := PrepCopy.Pipe.data_nat (p := p)
      have cn := PrepCopy.Pipe.count_nat (p := p)
      have pv := p.isLt
      refine q.frame.mono fun r hr => ?_
      have := hr.bounds
      simp only [buffered,spill,PrepCopy.Pipe.outsideWrite,Window]
      omega
  · have ob := ofileAddr_bounds k.isLt
    have ib := inodeAddr_toNat wr.reg.bound
    have rb := wr.reg.bound
    refine wr.frame.mono fun r hr => ?_
    have := hr.bounds
    simp only [fileOutside,fileFrame,buffered,spill,outsideOffset,ColdGuardWrite.outside,
      ColdGuardWrite.offPool,HighCopy.PoolLog,fileIndex,Window]
    omega

theorem writeFrame (hw : valid w) (src : Source w i sp ret (view a))
    (res : HighCert.TrapResult D w e a (RawPost w (view a) i sp ret) c) (v : Fin 16) :
    Frame (UserState.Reads v) a.cpu.external c.cpu.external := by
  obtain ⟨_,_,_,_,_,_,z,out,_,stable⟩ := res
  exact (writeReads src out v).trans (UserImage.reads_frame hw stable v)
end

end Kernel.Proofs.Direct.ProcessPipeCall
