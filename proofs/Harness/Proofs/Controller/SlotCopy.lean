import Harness.Proofs.Controller.CopyStep
import Harness.Proofs.Broker.SlotPatch
import Harness.Proofs.Virtual.Respond

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
namespace JobChannel.Controller.Slot2
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Kernel.Spec.Layout
open JobChannel.Startup.RingThree JobChannel.Startup.Window JobChannel.Startup.Virtual
open X86.Machine.Bindings.PhysicalAccess
open scoped JobChannel.Broker.Linked.Binary.Slot3
variable {a : Home} {live : Present} {m : Slot a live}
  {s t u origin : Cpu a live} {img : ByteArray} {i j n : Nat} {x v : Word} {b d : Bytes}

scoped instance unique (a : Home) (live : Present) : UniqueCells (Slot a live) where
  addr := by
    intro m x pred cell left right
    obtain ⟨y,eq,py⟩ := left
    obtain ⟨z,member,pz⟩ := right
    have e := eq.symm.trans (unique_byte py pz)
    exact e.symm ▸ member

variable {p : Harness.Pipe} {w : Word} {chunk : Bytes}
  {rs : List Signal} {out : Harness.Transfer} {z : Stop (Slot a live)}

theorem copyReply (req : Request origin p v s d b)
    (sp : Window.Span live v.toNat (d.length+b.length)) (lim : chunk.length ≤ b.length)
    (sep : p.writes = false → Virtual.Separate origin v (d.length+b.length)) (w : Word) :
    CopyReply origin p v d.length b.length s (Virtual.returned p s w chunk) w chunk := by
  refine ⟨restore req sp lim sep w,?_⟩
  have foot := Virtual.footprint req sp lim
  have delta := (Slot3.patch (s := s) (t := Virtual.returned p s w chunk) foot rfl rfl
    req.trap.here.ready).1
  rw [req.trap.regs.buf,advanced sp (by omega),Virtual.buffer] at delta
  cases h : p.writes <;> simpa [h] using delta

theorem cpuBefore {n : Nat} (c : CoreTransfer.Caller origin) (path : Path s t n)
    (e : Session origin p v t d b rs z) : Session origin p v s d b rs z := by
  induction path with
  | nil => exact e
  | cons cpu _ ih =>
    obtain ⟨user,before⟩ := internalSafe c cpu
    exact .cpu user before cpu.step (ih e)

theorem session (run : Runs origin p v s d b rs out) (c : CoreTransfer.Caller origin)
    (sp : Window.Span live v.toNat (d.length+b.length))
    (sep : p.writes = false → Virtual.Separate origin v (d.length+b.length)) :
    ∃ z, Session origin p v s d b rs z := by
  induction run with
  | user path _ ih =>
    obtain ⟨stop,e⟩ := ih sp sep
    exact ⟨stop,cpuBefore c path e⟩
  | complete exit _ | failed exit _ => exact ⟨_,.ret exit.rip⟩
  | waiting call => exact ⟨_,.wait call.trap.pc_is_call⟩
  | park call _ ih =>
    obtain ⟨stop,e⟩ := ih sp sep
    exact ⟨stop,.park call.trap.pc_is_call e⟩
  | @reply s d b rs out w n call amount _ ih =>
    have len : (d ++ b.take n).length + (b.drop n).length = d.length + b.length := by
      simp only [List.length_append,List.length_take,List.length_drop]
      omega
    have re := copyReply (chunk := b.take n) call sp (by rw [List.length_take]; omega) sep w
    obtain ⟨stop,e⟩ := ih _ re.reply (len.symm ▸ sp) (by rw [len]; exact sep)
    have size : copied s w = n := (call.trap.copied w).trans amount.symm
    refine ⟨stop,.reply (t := Virtual.returned p s w (b.take n)) call.trap.pc_is_call ?_ ?_⟩
    · rw [size]
      exact re
    · rw [size]
      exact e

end JobChannel.Controller.Slot2
