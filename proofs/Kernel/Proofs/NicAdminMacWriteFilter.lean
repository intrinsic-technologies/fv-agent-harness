import Kernel.Proofs.NicAdminMacWritePost

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.FsRun (RuntimeTables SameChannels)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def FilterDriverWindow (q : Addr) : Prop := 0x62a9c0 ≤ q.toNat ∧ q.toNat < 0x62a9ec

variable {w : InitialWorld} {i : Fin 16} {s ret : Addr} {x z : View}

theorem RawPost.filterDriver (src : Source w i s ret x) (hp : RawPost w x i s ret z) :
    Frame FilterDriverWindow x.ram z.ram := by
  have lo := src.area.lo
  have hi := src.area.hi
  have l16 := src.area.lower
  have l64 := src.area.deepBase src.deep
  have a80 : (s+80).toNat = s.toNat + 80 := addr_sum s 80 (by omega)
  have kb : kbuf.toNat = 0x629980 := rfl
  have cb := countBound x.regs[1]
  rcases hp with low | ⟨k,v,wr⟩
  · cases low with
    | stop v _ q =>
      refine q.frame.mono fun r hr => ?_
      unfold FilterDriverWindow at hr
      simp only [Window]
      omega
    | fail _ q =>
      refine q.frame.mono fun r hr => ?_
      unfold FilterDriverWindow at hr
      simp only [spill,Window]
      omega
    | pipe p _ _ _ _ _ q =>
      have dn := PrepCopy.Pipe.data_nat (p := p)
      have cn := PrepCopy.Pipe.count_nat (p := p)
      have pv := p.isLt
      refine q.frame.mono fun r hr => ?_
      unfold FilterDriverWindow at hr
      simp only [buffered,spill,PrepCopy.Pipe.outsideWrite,Window]
      omega
  · have ob := ofileAddr_bounds k.isLt
    have ib := inodeAddr_toNat wr.reg.bound
    have rb := wr.reg.bound
    refine wr.frame.mono fun r hr => ?_
    unfold FilterDriverWindow at hr
    simp only [fileOutside,fileFrame,buffered,spill,outsideOffset,ColdGuardWrite.outside,
      ColdGuardWrite.offPool,HighCopy.PoolLog,fileIndex,Window]
    omega

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
