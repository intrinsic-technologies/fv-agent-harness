import Harness.Proofs.ProcessDisclosureBuffer

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessDisclosure.Capture
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout
open Kernel.Spec.Guarantees.ProcessView (BytesAt)
open Kernel.Proofs.Direct Kernel.Proofs.Direct.PrepCopy
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
open Harness.Spec.Headline.ResultIO
open JobChannel.HTTPS.Agent

attribute [local irreducible] Harness.Spec.Runtime.Run.state

structure ReadLanding (r : KernelRun) (row : Row) (e : Event) (u v : Nat)
    (sp ret : Addr) : Prop where
  issued : e.issue < u
  order : u < v
  resumed : v ≤ e.resume
  args : ProcessPipeCall.Arguments r.state e.issue (view (r.state u))
  tree : UserState.Tree (r.state u).cpu.external 1
  stack : SysRead.Stack sp
  result : SlotModel.HighCert.TrapResult (fun _ => False) r.world r.env (r.state u)
    (fun y => SysRead.Post 1 sp ret (view (r.state u)) y ∧
      ProcessPipeCall.Response 1 row sp ret (view (r.state u)) y ∧
      ProcessPipeCall.Bounded (r.state u).cpu.GPR[1] y.regs[0]) (r.state v)
  after : Frame (UserState.Reads 1) (r.state v).cpu.external (r.state e.resume).cpu.external
  returned : (r.state e.resume).cpu.GPR[0] = (r.state v).cpu.GPR[0]
  unblocked : (r.state v).cpu.GPR[0] ≠ kBlock

def ReadLandings (r : KernelRun) (k n : Nat) : Prop :=
  ∀ row e, Visit r k n e → PipeRead r row e → 0 ≤ e.code r →
    ∃ u v sp ret, ReadLanding r row e u v sp ret

structure TransferAt (r : KernelRun) (row : Row) (e : Event) (u v n : Nat) : Prop where
  pos : 0 < n
  cap : n ≤ 4096
  code : e.code r = n
  head : pipeWord r row v 12 = (pipeWord r row u 12 + n) % 4096
  count : pipeWord r row v 16 + n = pipeWord r row u 16
  data : BytesAt (r.state e.resume) 1 (e.buf r) (readChunk r row u n)

variable {r : KernelRun} {row : Row} {e : Event} {k n u v : Nat} {sp ret : Addr}

private theorem codeSmall (le : n ≤ 4096) : (bump n).toInt = (n : Int) := by
  rw [BitVec.toInt_eq_toNat_cond,bump,addr_nat (by omega)]
  split <;> omega

private theorem transferAt (land : ReadLanding r row e u v sp ret)
    {y : View} (post : SysRead.Post 1 sp ret (view (r.state u)) y)
    (response : ProcessPipeCall.Response 1 row sp ret (view (r.state u)) y)
    (mt : Kernel.Proofs.Direct.HighCert.Matches (fun _ => False) y (view (r.state v)))
    (fr : Frame (Resume.StableByte r.world) y.ram (r.state v).cpu.external)
    (pos : 0 < SysRead.amount (view (r.state u)) row)
    (pipe : SysRead.Piped 1 row sp ret (SysRead.amount (view (r.state u)) row)
      (view (r.state u)) y) :
    TransferAt r row e u v (SysRead.amount (view (r.state u)) row) := by
  have hw := land.result.1.world
  have enough : SysRead.amount (view (r.state u)) row ≤
      SysRead.available (r.state u).cpu.external row := Nat.min_le_left _ _
  have cap := SysRead.amount_le (view (r.state u)) row
  have prog := pipe.progress enough
  have records : Frame FsRun.Records y.ram (r.state v).cpu.external :=
    fun a ha => mt.mem a (Kernel.Proofs.Direct.HighCert.Support.inputs _ (FsRun.Records.input ha))
  refine ⟨pos,cap,?_,?_,?_,?_⟩
  · rw [Event.code,land.returned]
    change (view (r.state v)).regs[0].toInt = _
    rw [mt.regs,pipe.back.result,codeSmall cap]
  · rw [headWord,headWord,ProcessPipeCall.headKeep records]
    exact prog.1
  · rw [countWord,countWord]
    have eq : SysRead.available (r.state v).cpu.external row = SysRead.available y.ram row :=
      congrArg BitVec.toNat (ProcessPipeCall.countKeep records row)
    rw [eq,prog.2]
    exact Nat.sub_add_cancel enough
  have slots := (Kernel.Proofs.Direct.UserImage.reads_frame hw fr 1).trans land.after
  have mem := ProcessPipeCall.readFrame (response.copied pos pipe).2
    (slots.mono fun _ hp => .inl hp)
  have tabs := (ProcessPipeCall.readTables (a := r.state u) (c := r.state v)
    hw land.stack post fr).trans (ProcessPipeCall.readsTables (a := r.state v)
      (c := r.state e.resume) land.after)
  exact destination (r := r) (e := e) (u := u) mem land.args land.tree tabs

theorem ReadLanding.classify (land : ReadLanding r row e u v sp ret)
    (read : PipeRead r row e) (ok : 0 ≤ e.code r) :
    (e.code r = 0 ∧ pipeWord r row u 16 = 0 ∧ pipeWord r row u 8 = 0) ∨
      ∃ size, TransferAt r row e u v size := by
  obtain ⟨_,_,_,_,_,_,y,⟨post,response,_⟩,mt,stable⟩ := land.result
  have same : (r.state v).cpu.GPR[0] = y.regs[0] := by
    change (view (r.state v)).regs[0] = _
    rw [mt.regs]
  have code : e.code r = y.regs[0].toInt := by rw [Event.code,land.returned,same]
  have nz : (view (r.state u)).regs[1] ≠ 0 := by
    rw [land.args.len]
    intro empty
    have len := read.2.2.1
    rw [Event.len,empty] at len
    exact (by decide : (0#64).toNat ≠ 8192) len
  have h := response.effect
  rw [SysRead.PipeResult,ite_eq_right nz] at h
  split at h
  · rename_i none
    have out := h.back.result
    unfold SysRead.emptyResult at out
    split at out
    · rename_i closed
      refine .inl ⟨?_,(countWord r row u).trans none,?_⟩
      · rw [code,out]
        rfl
      · exact (writerWord r row u).trans (congrArg BitVec.toNat closed)
    · exact (land.unblocked (same.trans out)).elim
  rename_i ne
  split at h
  · exact .inr ⟨_,transferAt land post response mt stable (SysRead.amount_pos nz ne) h⟩
  rw [code,h.back.result] at ok
  exact ((by decide : ¬ 0 ≤ Kernel.Proofs.Direct.UserCopy.Leaf.fault.toInt) ok).elim

theorem ReadLandings.positive (h : ReadLandings r k n) :
    ∀ row e, Visit r k n e → PipeRead r row e → 0 < e.code r →
      ∃ data, BytesAt (r.state e.resume) 1 (e.buf r) data ∧
        e.code r = data.length ∧ data.length ≤ 4096 := by
  intro row e visit read pos
  obtain ⟨u,v,sp,ret,land⟩ := h _ _ visit read (Int.le_of_lt pos)
  rcases land.classify read (Int.le_of_lt pos) with ⟨zero,_⟩ | ⟨size,copy⟩
  · exact (Int.ne_of_gt pos zero).elim
  exact ⟨readChunk r row u size,copy.data,by simpa only [readChunk,List.length_ofFn] using copy.code,
    by simpa only [readChunk,List.length_ofFn] using copy.cap⟩

end Harness.Proofs.ProcessDisclosure.Capture
