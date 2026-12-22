import Harness.Proofs.Transport.ReceiveRoutineExit

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock.Routine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure Bio
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {s t root : Slot.CPU} {n i j : Nat} {vs : List Word} {ra : Word}

theorem invoke (h : SavedArgs root s 0x16be (n+1) ra) :
    ∃ t, Edges root s t ∧ ReceiveCall root s t n ra := by
  have p := h.point
  obtain ⟨a,pa,dst,cap,k⟩ := prepare (Bio.atFrame p)
  have sp : stackPtr a = stackPtr s := k 4 (by decide)
  have q := Bio.afterFrame p pa.toCertPath sp
  obtain ⟨t,call⟩ := pa.toAt.call q.bank.room 0xddc 0x16e4 0xfffff6f8
    (pinned16df p.wide) rfl rfl (by decide)
  obtain ⟨pt,dist,ch⟩ := Bio.pushed q call
  have size := h.dist
  rw [sp] at dist ch
  have edge := CertStep.ofStep pa.toAt (op16df p.wide)
    ⟨pa.ip,q.bank.room⟩ (pinned16df p.wide) (by decide)
    (by rw [call.rip]; decide) call.step
  refine ⟨t,(pa.edges root).join (.one (by rw [pa.ip]; decide) edge
      (ch.expand (by omega) (by omega))),pa.walk.join (.one edge),pt,by omega,
    by rw [call.sp,pushAddr,BitVec.sub_add_cancel,sp,h.sp],?_,?_,?_,?_,
    (Binary.Change.still pa.mem).then ch⟩
  · rw [call.keep 7 (by decide),dst,h.pointer]
  · rw [call.keep 6 (by decide),cap,h.length]
  · rw [call.keep 3 (by decide),k 3 (by decide),h.length]
  intro j free
  have subset : ∀ j ∈ ([12,13,15] : List Reg), j ∉ ([4] : List Reg) ∧
      j ∉ ([0,1,2,6,7] : List Reg) := by decide
  obtain ⟨h4,hk⟩ := subset j free
  rw [call.keep j h4,k j hk,h.kept j free]

private theorem keepArgs (h : SavedArgs root s i n ra) (p : ReadPath s t j)
    (k : Keep s t [0,1,2]) : SavedArgs root t j n ra := by
  have sp : stackPtr t = stackPtr s := k 4 (by decide)
  refine ⟨Bio.afterFrame h.point p.toCertPath sp,by rw [sp,h.sp],by rw [sp,h.dist],
    (k 3 (by decide)).trans h.length,(k 14 (by decide)).trans h.pointer,?_⟩
  intro r hr
  have sub : ∀ r ∈ ([12,13,15] : List Reg), r ∉ ([0,1,2] : List Reg) := by decide
  exact (k r (sub r hr)).trans (h.kept r hr)

theorem fromClock : FromClock := by
  intro root s ra h access limit safe
  obtain ⟨v,branch,k⟩ := deadline h.point access
  rcases branch with ⟨p,_⟩ | p
  · have a := keepArgs h p k
    obtain ⟨u,w,back⟩ := restoreCaller a.point limit safe a.sp a.kept
    exact ⟨u,(p.edges root).join w,.still (back.mem.trans p.mem),
      .inl ⟨p.walk.join back.path,back.ready,back.rip,back.stack,back.mem.trans p.mem,back.kept⟩⟩
  · have a := keepArgs h p k
    obtain ⟨u,w,call⟩ := invoke (n := 41) a
    have dist := a.dist
    exact ⟨u,(p.edges root).join w,
      (Binary.Change.still p.mem).then (call.delta.expand (by omega) (by omega)),.inr ⟨v,call⟩⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock.Routine
