import Harness.Proofs.ProcessServiceCallsResume
import Harness.Proofs.HighMainBootSpec
import Harness.Proofs.ProcessTransportCursorClock

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked
open Kernel.Spec.Guarantees Kernel.Spec.PageTable Kernel.Spec.Elf
open _root_.Harness.Spec.Runtime (large)
open _root_.Kernel.Proofs.Direct.ProcessSwitch (Simd)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

/-- The physical syscall result needed by both the service scheduler and the
instruction trace. No precondition restricts the size or contents of inode 3. -/
def TokenReads : Prop :=
  ∀ {r : KernelRun} {k j l : Nat}, FirstUser r.state k → k ≤ j → r.Covered l →
    ProcessView.Next r.state 0 j l → ProcessView.Call large r.state 0 j →
    ProcessView.nr r.state j = 36 → TokenMapped r j →
    let file := r.world.payload 3
    let dst := (r.state j).cpu.GPR[7].toNat
    let n := (r.state l).cpu.GPR[0].toNat
    ProcessView.Registers r.state j l ∧ Simd (r.state j) (r.state l) ∧
    ProcessView.Frame 0 (r.state j) (r.state l) (ProcessView.Buffer (r.state j) 0 dst 1024) ∧
    ((1 ≤ n ∧ n ≤ 1024) ↔ (1 ≤ file.size ∧ file.size ≤ 1024)) ∧
    ((1 ≤ file.size ∧ file.size ≤ 1024) → n = file.size ∧
      (∀ d, d < file.size →
        userMappedByte (r.state l).cpu.external (dst+d) (baByte file d) 0) ∧
      ProcessView.Frame 0 (r.state j) (r.state l) (ProcessView.Buffer (r.state j) 0 dst file.size))

theorem TokenReads.resume (reads : TokenReads) : TokenResume := by
  intro r k j l first kj cov next call num mapped
  obtain ⟨regs,fp,frame,_⟩ := reads first kj cov next call num mapped
  refine .inl ⟨regs,fp,?_⟩
  rw [ite_eq_right (show ProcessView.nr r.state j ∉ [18,19,20] by rw [num]; decide)]
  refine ⟨frame.tables,frame.mappings,?_⟩
  intro p hp outside
  apply frame.bytes p hp
  intro touched
  apply outside
  unfold ProcessView.nr at num
  rw [ProcessView.output,num]
  exact ⟨rfl,touched⟩

private theorem copied {r : KernelRun} {j l : Nat} {issue back : Slot.CPU} {file : ByteArray}
    (space : Binary.WritableRange issue Launch.Machine.keyAddr 1024)
    (fit : file.size ≤ 1024)
    (ret : SlotReturn 0 r.state j l issue back Launch.Machine.keyAddr file.size)
    (bytes : ∀ d, d < file.size → userMappedByte (r.state l).cpu.external
      (Launch.Machine.keyAddr.toNat+d) (baByte file d) 0) :
    Launch.Machine.FileBytes back file := by
  constructor
  · intro i lt
    have w := (space.move ret.delta).bytes i (Nat.lt_of_lt_of_le lt fit)
    exact ⟨w.low,w.mem⟩
  · intro i lt
    obtain ⟨_,_,mapped,byte⟩ := bytes i lt
    have valid := tokenArea.span i (Nat.lt_of_lt_of_le lt fit)
    rw [ret.copy i lt,Slot.ProcessLaunch.userByteAddress_unique (ret.mapped _ valid) mapped]
    exact byte

/-- Use the exact output footprint on success. On a rejected length the
continuation is allowed to observe a change anywhere in the destination and
must erase the entire buffer. -/
theorem TokenReads.returned (reads : TokenReads) : HighMain.TokenReturn := by
  intro r k t j l a issue p view kj lt here entry ret pending
  have order := ret.next.order
  have first : FirstUser r.state k := by
    rw [p.first]
    rcases (_root_.Harness.Proofs.ProcessCut.start r t).2 with start | ⟨_,none⟩
    · exact start
    · exact (none j (by omega) here.user.1).elim
  have num := here.number (i := 36) pending.number
  have dest : (r.state j).cpu.GPR[7] = Launch.Machine.keyAddr :=
    (here.agree.regs.gpr ⟨7,by decide⟩).symm.trans pending.buffer
  obtain ⟨regs,fp,full,count,copy⟩ := reads first kj (p.cov.mono lt) ret.next entry.call num
    (tokenMapped here dest)
  rw [dest] at full copy
  have live : BoundaryBacked 0 (r.state l) :=
    view.backed 0 l (by omega) (by omega) ret.next.stop
  let file := r.world.payload 3
  suffices finish : ∀ n, n ≤ 1024 → (1 ≤ file.size ∧ file.size ≤ 1024 → n = file.size) →
      ProcessView.Frame 0 (r.state j) (r.state l)
        (ProcessView.Buffer (r.state j) 0 Launch.Machine.keyAddr.toNat n) →
      ∃ back, Boundary r l back ∧ Launch.Machine.ReadResult issue back file by
    by_cases valid : 1 ≤ file.size ∧ file.size ≤ 1024
    · exact finish file.size valid.2 (fun _ => rfl) (copy valid).2.2
    · exact finish 1024 (Nat.le_refl _) (fun ok => (valid ok).elim) full
  intro n fit length frame
  have area : Window.Span Slot.pages Launch.Machine.keyAddr.toNat n :=
    fun d hd => tokenArea.span d (Nat.lt_of_lt_of_le hd fit)
  obtain ⟨back,saved⟩ := resumeSlot (ptr := Launch.Machine.keyAddr) here.agree
    pending.frame.ready here.mapped live regs fp frame area (fun _ hit => hit)
  refine ⟨back,ret.boundary view kj lt saved,saved.ready,?_,saved.sp,saved.saved,?_,
    saved.delta.expand (Nat.le_refl _) (Nat.add_le_add_left fit _),?_,?_⟩
  · rw [saved.ip,entry.pc,pending.frame.rip]
    rfl
  · change back.GPR[2] = issue.GPR[2]
    rw [saved.agree.regs.gpr ⟨2,by decide⟩,here.agree.regs.gpr ⟨2,by decide⟩]
    exact regs.gpr 2 (by decide) (by decide)
  · rw [saved.result]
    exact count
  · intro valid
    obtain ⟨size,bytes,_⟩ := copy valid
    have exactLength := length valid
    subst n
    exact ⟨by rw [saved.result]; exact size,
      copied (r := r) (file := file) pending.space valid.2 saved bytes,saved.delta⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
