import Kernel.Proofs.NicAdminMacWritePos
import Kernel.Proofs.BootPTInstall
import Kernel.Proofs.DwordCompareWriteResult

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.FsRun (RuntimeTables SameChannels)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def WriteKept (q : Addr) : Prop := q.toNat < 0x211d60 ∨ BootPT.area q

def DriverWindow (q : Addr) : Prop := 0x62a9d8 ≤ q.toNat ∧ q.toNat < 0x62a9ec

def CallerWindow (s q : Addr) : Prop := (s+112).toNat ≤ q.toNat ∧ q.toNat < 0x1240000

variable {w : InitialWorld} {i : Fin 16} {s ret : Addr} {x z : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem RawPost.abi (hp : RawPost w x i s ret z) : ∃ v, ABI x (s+80) ret v z :=
  hp.elim (fun q => q.abi) (fun ⟨_,v,q⟩ => ⟨v,q.out⟩)

omit [Kernel.Proofs.NetworkConfig] in
theorem RawPost.kept (src : Source w i s ret x) (hp : RawPost w x i s ret z) :
    Frame WriteKept x.ram z.ram := by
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
      unfold WriteKept BootPT.area at hr
      simp only [Window]
      omega
    | fail _ q =>
      refine q.frame.mono fun r hr => ?_
      unfold WriteKept BootPT.area at hr
      simp only [spill,Window]
      omega
    | pipe p _ _ _ _ _ q =>
      have dn := PrepCopy.Pipe.data_nat (p := p)
      have cn := PrepCopy.Pipe.count_nat (p := p)
      have pv := p.isLt
      refine q.frame.mono fun r hr => ?_
      unfold WriteKept BootPT.area at hr
      simp only [buffered,spill,PrepCopy.Pipe.outsideWrite,Window]
      omega
  · have ob := ofileAddr_bounds k.isLt
    have ib := inodeAddr_toNat wr.reg.bound
    have rb := wr.reg.bound
    refine wr.frame.mono fun r hr => ?_
    unfold WriteKept BootPT.area at hr
    simp only [fileOutside,fileFrame,buffered,spill,outsideOffset,ColdGuardWrite.outside,
      ColdGuardWrite.offPool,HighCopy.PoolLog,fileIndex,Window]
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem RawPost.driver (src : Source w i s ret x) (hp : RawPost w x i s ret z) :
    Frame DriverWindow x.ram z.ram := by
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
      unfold DriverWindow at hr
      simp only [Window]
      omega
    | fail _ q =>
      refine q.frame.mono fun r hr => ?_
      unfold DriverWindow at hr
      simp only [spill,Window]
      omega
    | pipe p _ _ _ _ _ q =>
      have dn := PrepCopy.Pipe.data_nat (p := p)
      have cn := PrepCopy.Pipe.count_nat (p := p)
      have pv := p.isLt
      refine q.frame.mono fun r hr => ?_
      unfold DriverWindow at hr
      simp only [buffered,spill,PrepCopy.Pipe.outsideWrite,Window]
      omega
  · have ob := ofileAddr_bounds k.isLt
    have ib := inodeAddr_toNat wr.reg.bound
    have rb := wr.reg.bound
    refine wr.frame.mono fun r hr => ?_
    unfold DriverWindow at hr
    simp only [fileOutside,fileFrame,buffered,spill,outsideOffset,ColdGuardWrite.outside,
      ColdGuardWrite.offPool,HighCopy.PoolLog,fileIndex,Window]
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem RawPost.caller (src : Source w i s ret x) (hp : RawPost w x i s ret z) :
    Frame (CallerWindow s) x.ram z.ram := by
  have lo := src.area.lo
  have hi := src.area.hi
  have l16 := src.area.lower
  have l64 := src.area.deepBase src.deep
  have a80 : (s+80).toNat = s.toNat + 80 := addr_sum s 80 (by omega)
  have a112 : (s+112).toNat = s.toNat + 112 := addr_sum s 112 (by omega)
  have kb : kbuf.toNat = 0x629980 := rfl
  have cb := countBound x.regs[1]
  rcases hp with low | ⟨k,v,wr⟩
  · cases low with
    | stop v _ q =>
      refine q.frame.mono fun r hr => ?_
      unfold CallerWindow at hr
      simp only [Window]
      omega
    | fail _ q =>
      refine q.frame.mono fun r hr => ?_
      unfold CallerWindow at hr
      simp only [spill,Window]
      omega
    | pipe p _ _ _ _ _ q =>
      have dn := PrepCopy.Pipe.data_nat (p := p)
      have cn := PrepCopy.Pipe.count_nat (p := p)
      have pv := p.isLt
      refine q.frame.mono fun r hr => ?_
      unfold CallerWindow at hr
      simp only [buffered,spill,PrepCopy.Pipe.outsideWrite,Window]
      omega
  · have ob := ofileAddr_bounds k.isLt
    have ib := inodeAddr_toNat wr.reg.bound
    have rb := wr.reg.bound
    refine wr.frame.mono fun r hr => ?_
    unfold CallerWindow at hr
    simp only [fileOutside,fileFrame,buffered,spill,outsideOffset,ColdGuardWrite.outside,
      ColdGuardWrite.offPool,HighCopy.PoolLog,fileIndex,Window]
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem LowReturn.toOutcome (h : LowReturn x i s ret z) : LowOutcome w x i s ret z := by
  cases h with
  | stop v val q => exact .stop v val q.toReturned.abi (q.frame.mono fun _ h => h.2)
  | fail bad q => exact .fail bad q.out (q.frame.mono fun _ h => h.2)
  | pipe p live some pos room ok q =>
    exact .pipe p live some pos room ok
      ⟨q.out,q.frame.mono fun _ h => h.2,q.fixed,q.head,q.progress,q.bound,q.copied⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem RawPost.tables (src : Source w i s ret x) (hp : RawPost w x i s ret z) :
    RuntimeTables w z.ram ∧ SameChannels x.ram z.ram := by
  rcases hp with low | ⟨_,_,wr⟩
  · exact (LowReturn.toOutcome (w := w) low).tables src.area src.tables
  · exact ⟨wr.tables,wr.channels⟩

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
