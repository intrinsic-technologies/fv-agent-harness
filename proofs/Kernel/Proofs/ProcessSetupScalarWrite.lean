import Kernel.Proofs.ProcessSetupScalarWriteSpec
import Kernel.Proofs.PrepMapRead
import Kernel.Proofs.FsRecoveryPutFiles

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSetup
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber)
open Kernel.Proofs.KernelObjects.FdPipe.Linked (fileField_toNat)
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.FsRecovery.Close
open SlotModel.DwordCompare.Write
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k j l : Nat} {i : Fin 16} {m n : Ram}
  {s ret bp bx : Addr} {x y : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem tagKind (m : Ram) (o : Fin 128) : tag m o = ofKind m o.val := by
  unfold tag
  rw [FsRun.linked_file]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
private theorem kindWord (m : Ram) (o : Fin 128) :
    ofKind m o.val =
      (ramReadU32 m (Transport.openFileAddr FsRun.lm o.val + 4)).toBitVec := by
  have bound := ofileAddr_bounds o.isLt
  have addr : (ofileAddr o.val + 4).toNat = (ofileAddr o.val).toNat + 4 := addr_sum _ 4 (by omega)
  exact PrepMap.load32 (a := ofileAddr o.val + 4) m (by omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem NoRegular.channels (h : NoRegular m i) (ch : FsRun.SameChannels m n) :
    NoRegular n i := by
  intro d o slot
  have eq : slotNumber m i d = slotNumber n i d := by
    rw [FsRun.slot_read, FsRun.slot_read, FsRun.fd_low, FsRun.fd_low, ch.fd]
  have tagEq : ofKind m o.val = ofKind n o.val := by
    rw [kindWord m o, kindWord n o, ch.kind o]
  rw [← tagEq]
  exact h d o (eq.trans slot)

theorem ServiceAt.noRegular (h : ServiceAt w e sig b k j l) (i : Fin 16) :
    NoRegular (traceWith e sig b j).cpu.external i := by
  apply NoRegular.channels _ (FsRun.TableBytes.channels
    (h.records.mono fun _ hp => FsRun.TableBytes.records hp))
  intro d o slot
  rw [FsRun.slot_read, (FsRun.boot_fd h.topology i d).1] at slot
  have roles := FsRun.endpoint_cases (i := i) (fd := d) slot (by omega)
  have small : o.val < 8 := by
    rcases roles with ⟨_,h|h⟩|⟨_,h|h⟩|⟨_,h|h|h|h⟩ <;> omega
  have tag := (h.topology.2.2.2.2.2 ⟨o.val,small⟩).2.1
  rw [kindWord _ o, tag]
  change (3 + o.val % 2).toUInt32.toBitVec = 3 ∨ (3 + o.val % 2).toUInt32.toBitVec = 4
  rcases (show o.val % 2 = 0 ∨ o.val % 2 = 1 by omega) with he | he <;> rw [he] <;> decide

omit [Kernel.Proofs.NetworkConfig] in
theorem writeMetadata (src : Source w i s ret x) (post : RawPost w x i s ret y)
    (nr : NoRegular x.ram i) : Frame FsRun.Metadata x.ram y.ram := by
  have lo := src.area.lo
  have hi := src.area.hi
  have l16 := src.area.lower
  have a80 : (s+80).toNat = s.toNat + 80 := addr_sum s 80 (by omega)
  have kb : kbuf.toNat = 0x629980 := rfl
  have cb := countBound x.regs[1]
  rcases post with low | ⟨o,v,wr⟩
  · cases low with
    | stop v _ q =>
      refine q.frame.mono fun r hr => ?_
      simp only [FsRun.Metadata,Window] at hr
      simp only [Window]
      omega
    | fail _ q =>
      refine q.frame.mono fun r hr => ?_
      simp only [FsRun.Metadata,Window] at hr
      simp only [spill,Window]
      omega
    | pipe p _ _ _ _ _ q =>
      have dn := PrepCopy.Pipe.data_nat (p := p)
      have cn := PrepCopy.Pipe.count_nat (p := p)
      have pv := p.isLt
      refine q.frame.mono fun r hr => ?_
      simp only [FsRun.Metadata,Window] at hr
      simp only [buffered,spill,PrepCopy.Pipe.outsideWrite,Window]
      omega
  obtain ⟨d,_,sel⟩ := wr.reg.slot
  have kind := wr.reg.tag
  rcases nr d o sel with pipe | pipe <;> rw [pipe] at kind <;> contradiction

omit [Kernel.Proofs.NetworkConfig] in
theorem putMetadata {o : Fin 128} {words : Nat}
    (h : PutEffect m s bp bx o words n) (st : SlotModel.FsRecovery.Close.Room s 40)
    (pipe : tag m o = 3 ∨ tag m o = 4) : Frame FsRun.Metadata m n := by
  intro a ha
  simp only [FsRun.Metadata,Window] at ha
  have f0 := fileField_toNat (i := o.val) (off := 0) (by omega)
  have f4 := fileField_toNat (i := o.val) (off := 4) (by omega)
  have dec : peek (decremented m o) a = peek m a := by
    apply (dec_frame m o).outside
    simp only [outside_cons,outside_nil]
    omega
  cases h with
  | shared _ _ eq => rw [eq]; exact dec
  | last _ mid rel eq =>
    have low := st.three (by decide)
    have saves : peek (pushed m s bp bx o) a = peek (decremented m o) a := by
      apply (save3_frame st (by decide) _ _ _ _).outside
      simp only [outside_cons,outside_nil]
      unfold SlotModel.FsRecovery.Close.Room at st
      omega
    have same : peek mid a = peek (pushed m s bp bx o) a := by
      cases rel with
      | pipe off which hp ram =>
        rw [ram]
        apply (pipe_frame _ hp (off := off) (by rcases which with h | h <;> omega)).outside
        simp only [pipeWrites,outside_cons,outside_nil]
        omega
      | inode which _ _ _ =>
        rcases pipe with p | p <;> rw [p] at which <;> exact absurd which (by decide)
    rw [eq,← dec,← saves,← same]
    apply (untag_frame mid o).outside
    simp only [outside_cons,outside_nil]
    omega

theorem scalarFrames : ScalarFrames :=
  ⟨ServiceAt.noRegular,NoRegular.channels,putMetadata⟩

end Kernel.Proofs.Direct.ProcessSetup
