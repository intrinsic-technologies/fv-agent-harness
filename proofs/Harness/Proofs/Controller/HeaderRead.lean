import Harness.Proofs.Controller.Listening
import Harness.Proofs.Controller.ReplyDecision
import Harness.Proofs.Controller.ReplyDecode

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {pipe : Harness.Pipe} {rs : List Signal} {out : Harness.Transfer} {z : Stop σ}
variable {r : ReplyHead} {ed : Edition} {cfg : Harness.Config}
variable [Separate σ]

theorem Listening.landed (start : Listening img s d)
    (h : Dispatch img s t a 0x141 0x146 [] .reply headerAddr r.bytes)
    (e : Session a .reply headerAddr a [] r.bytes rs z)
    (ret : CoreTransfer.Returned a z.state v) :
    Reading img s z.state 0x146 ∧ gpr z.state 13 = 2 ∧ gpr z.state 0 = v := by
  have sp := h.same.trans start.sp
  have back := h.invocation.back e ret (lo := headerAddr.toNat) (by decide)
    (by rw [sp]; decide) (by intro _; rw [r.length,sp]; decide)
  have delta := back.delta
  rw [sp] at delta
  have kept := thenKept h.kept back.saved
  refine ⟨⟨back.point,back.sp.trans sp,fun j ok _ =>
    kept _ ((show persistent ⊆ preserved by decide) ok),?_⟩,
    (kept 13 (by decide)).trans start.io,back.result⟩
  exact (Binary.Change.still h.setup.mem).then (delta.expand (by decide) (Nat.le_refl _))

theorem Listening.checked (start : Listening img s d) (file : inputMain.found img)
    (h : Dispatch img s t a 0x141 0x146 [] .reply headerAddr r.bytes)
    (e : Session a .reply headerAddr a [] r.bytes rs z)
    (ok : (Harness.transfer r.bytes (rs.map Signal.outcome)).status = .complete) :
    ∃ u, Compiled.Cursor inputMain z.state u (if r.accept then 0x183 else 0x1b0) ∧
      Reading img s u (if r.accept then 0x183 else 0x1b0) ∧
      gpr u 13 = (if r.failure then 2 else 1) ∧
      gpr u 7 = word r.size ∧ gpr u 14 = itemsAddr := by
  have agrees := h.invocation.admits e
  have fin := agrees.endState
  rw [ok] at fin
  obtain ⟨landed,io,value⟩ := start.landed h e fin.2
  have data := agrees.bytes
  rw [agrees.sent,List.nil_append,(Harness.transfer_prefix ..).2 ok] at data
  obtain ⟨b,path,pb,len,tag,items,kept⟩ :=
    replyFields file landed.point value (start.space.move landed.delta) data
  obtain ⟨u,tail,rest,status⟩ :=
    classify file pb tag len ((kept 13 (by decide)).trans io)
  refine ⟨u,path.join tail,landed.next (path.join tail) ?_,status,
    (rest 7 (by decide)).trans len,(rest 14 (by decide)).trans items⟩
  intro j member
  have free := (show ∀ j ∈ ([3,4,5,12,15] : List Reg),
    j ∉ ([0,13] : List Reg) ∧ j ∉ ([0,7,14] : List Reg) by decide) j member
  exact (rest j free.1).trans (kept j free.2)

theorem Listening.failed [StackModel σ] (start : Listening img s d) (file : inputMain.found img)
    (h : Dispatch img s t a 0x141 0x146 [] .reply headerAddr r.bytes)
    (e : Session a .reply headerAddr a [] r.bytes rs z)
    (err : (Harness.transfer r.bytes (rs.map Signal.outcome)).status = .failed) :
    ∃ u, Compiled.Cursor inputMain z.state u 0x1b0 ∧ Reading img s u 0x1b0 ∧
      gpr u 13 = 2 ∧ gpr u 14 = itemsAddr := by
  have fin := (h.invocation.admits e).endState
  rw [err] at fin
  obtain ⟨landed,io,value⟩ := start.landed h e fin.2
  obtain ⟨u,path,_,items,keep⟩ := readFailed file landed.point value
    (start.space.move landed.delta) (landed.bp start) landed.sp
  refine ⟨u,path,landed.next path ?_,(keep 13 (by decide)).trans io,items⟩
  intro j member
  exact keep j ((show ∀ j ∈ ([3,4,5,12,15] : List Reg), j ∉ ([7,14] : List Reg) by decide) j member)

end JobChannel.Controller
