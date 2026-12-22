import Kernel.Proofs.ProcessFilesDomainClose
import Kernel.Proofs.ProcessFilesDupPhysical
import Kernel.Proofs.ProcessFilesSeek

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.FdPipe
open SlotModel.FsRun.Dup2
open SlotModel.FsRun.Fcntl (slot_nat ref_nat file counted Valid)
open SlotModel.FsRecovery.Close (Room)
open SlotModel.SysSeek (onReads choose ReadByte)
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {x y z : View} {i : Fin 16} {m : Ram} {d : Addr} {words : Nat}

theorem Domain.fdPut (old : Domain m) (small : d.toNat < 32)
    (a : BitVec 16) (b : BitVec 8) :
    Domain (SlotModel.FsRun.Fcntl.put m i d a b) := by
  apply old.frame
  apply (put_outside small m a b).mono
  have addr := slot_nat i small
  intro q hp hit
  unfold FsRun.Metadata Window at hp
  unfold Window at hit
  omega

theorem Domain.acquire (old : Domain x.ram) (sp : x.regs[4] = 0x123ff18)
    (b : Body x y) (ok : Valid (file x.ram i x.regs[6])) :
    Domain (counted (SlotModel.FsRun.Dup2.frame (x.regs[4]-40) y) (file y.ram i y.regs[6])) := by
  have stack : SlotModel.FsRun.Fcntl.Stack x.regs[4] := by
    rw [sp]; unfold SlotModel.FsRun.Fcntl.Stack; decide
  obtain ⟨area,low⟩ := stackArea stack
  have valid : Valid (file y.ram i y.regs[6]) := by rw [file_body b]; exact ok
  have := ref_nat valid
  have := valid.2
  rw [← b.ram] at old
  exact (old.outside (frame_wf area low y) (.inr (by omega))).outside
    (counted_wf _ valid) (.inl (by omega))

theorem Domain.dup {tables : FdTables x.ram} (old : Domain x.ram)
    (sp : x.regs[4] = 0x123ff18) (post : Dup2Post x i 0x200cae words tables z) :
    Domain z.ram := by
  rcases post with ⟨_,back⟩ | ⟨y,b,e,_,_,_,_,_,ram⟩ |
    ⟨y,_,small,b,e,_,_,_,_,mid,put,ram⟩
  · rw [back.ram]
    exact old
  · obtain ⟨_,small,ok⟩ := notEarly e
    rw [ram,emptyRam]
    exact (old.acquire sp b ok).fdPut small _ _
  obtain ⟨_,_,ok⟩ := notEarly e
  have s48 : ((x.regs[4]-40)-8).toNat = 0x123fee8 := by rw [sp]; rfl
  have st : Room ((x.regs[4]-40)-8) 40 := by unfold Room; rw [s48]; decide
  have entry : Domain (callRam x y i) := by
    unfold callRam
    exact ((old.acquire sp b ok).fdPut (i := i) small 0 0).outside
      (Linked.store_frame _ _ _ (by omega)) (.inr (by omega))
  rw [ram]
  exact (entry.put put st).fdPut small _ _

variable [Kernel.Proofs.NetworkConfig]

theorem Domain.dupAt : Regular.AtResult Domain DupAt := by
  intro w e sig b j i n ip t c _ _ ans old
  obtain ⟨_,_,_,src,_,h,_,_,_,_,_,fresh,hd,mt,_,_,_,_,_,_,_,_,post,_,_,vm⟩ := ans
  have sp : (view h).regs[4] = 0x123ff18 := by
    rw [mt.regs,hd.keep 4 (by decide) (by decide),fresh.spAt]
  have entry : Domain (view h).ram :=
    old.frame ((DupAt.enter src fresh hd mt).mono fun _ hp => .inl hp)
  exact (entry.dup sp post).actual vm

theorem Domain.seekAt : Regular.AtResult Domain SeekAt := by
  intro w e sig b j i n ip t c _ _ ans old
  obtain ⟨_,_,_,src,_,_,x,_,_,start,_,_,_,_,_,_,_,_,_,_,ret,vm⟩ := ans
  have pre : Frame ReadByte (traceWith e sig b j).cpu.external x.ram :=
    (src.frame.mono fun _ hp => ReadByte.input hp).trans
      (start.frame.mono fun _ hp => onReads i hp)
  let q := choose x.ram i x.regs[6] x.regs[2] x.regs[1]
  have body : Frame FsRun.Metadata (q.update x.ram) c.cpu.external := by
    refine (ret.frame.mono ?_).trans
      (vm.mem.mono fun _ hp => FsRun.Records.input (FsRun.TableBytes.records (.inl hp)))
    exact fun _ hp => SlotModel.SysRead.Secure.dispatch_records (FsRun.TableBytes.records (.inl hp))
  exact ((old.read pre).frame ((q.fields x.ram).mono fun _ hp => .inl hp)).frame body

end Kernel.Proofs.Direct.ProcessFiles
