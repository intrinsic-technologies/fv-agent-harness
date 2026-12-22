import Harness.Proofs.Virtual.Data
import Harness.Proofs.Virtual.Populate
import Harness.Proofs.Transfer.Prefix

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Startup.Virtual
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Kernel.Spec.Layout
open JobChannel.Startup.RingThree JobChannel.Startup.Window
open X86.Machine.Bindings.PhysicalAccess
variable {a : Home} {live : Present}

open JobChannel.CoreTransfer JobChannel.Harness JobChannel.Gate

variable {s t origin : Cpu a live} {p : Pipe} {d b : Bytes} {v : Address}

structure Separate (origin : Cpu a live) (v : Address) (n : Nat) : Prop where
  text : ∀ i < n, ∀ x ∈ codeRange (pcAt imageOffset) code, bump v i ≠ x.1
  stack : ∀ i < n, ∀ x, x = pushAddr origin ∨ x = stackPtr origin →
    ∀ j < 8, bump v i ≠ bump x j

def buffer (p : Pipe) (b : Bytes) : Bytes := if p.writes then [] else b
def returned (p : Pipe) (s : Cpu a live) (word : Address) (chunk : Bytes) : Cpu a live :=
  { s with
    GPR := Vector.set s.GPR 0 word
    RIP := pc (sysOff p + 2)
    external := virtual a live (place a s.external.ram (gpr s 6) (buffer p chunk)) }

theorem preserved_regs (s : Cpu a live) (p : Pipe) (v : Address) (b : Bytes) :
    Keep s (returned p s v b) [0,1,11] := by
  intro j ne
  have nz : j.toNat ≠ 0 := by
    intro eq
    have zero : j = 0 := BitVec.eq_of_toNat_eq eq
    simp [zero] at ne
  change ((Vector.set s.GPR 0 v)[j.toNat]'j.isLt).setWidth 64 = (s.GPR[j.toNat]'j.isLt).setWidth 64
  rw [Vector.getElem_set_ne _ _ (Ne.symm nz)]

variable [Bindings] {w : Address} {chunk : Bytes}

theorem footprint (req : Request origin p v s d b) (sp : Span live v.toNat (d.length+b.length))
    (lim : chunk.length ≤ b.length) :
    Span live (gpr s 6).toNat (buffer p chunk).length := by
  rw [req.trap.regs.buf,advanced sp (by omega)]
  apply subspan sp
  cases wr : p.writes <;> simp [buffer,wr,lim]

theorem restore (req : Request origin p v s d b) (sp : Span live v.toNat (d.length+b.length))
    (lim : chunk.length ≤ b.length) (sep : p.writes = false → Separate origin v (d.length+b.length))
    (w : Address) :
    Reply origin p v d.length b.length s (returned p s w chunk) w chunk := by
  let t := returned p s w chunk
  have trial := footprint req sp lim
  have fx : Within a (gpr s 6).toNat (buffer p chunk).length s.external.ram t.external.ram :=
    placement a s.external.ram (gpr s 6) (buffer p chunk)
  have src := req.trap.here
  have state : Ok s := src.ready.model
  have ready : ReadyToStep t := src.ready.of_fixedPart_model rfl
    (state.fixed rfl (state.holes.preserved (fx.tables trial)))
  have eq (x : Address) (away : p.writes = false →
      ∀ i < d.length+b.length, bump v i ≠ x) :
      PhysicalMemory.read t.external x = PhysicalMemory.read s.external x := by
    apply fx.other trial
    intro i hi
    unfold buffer at hi
    split at hi
    · contradiction
    · rename_i rd
      rw [req.trap.regs.buf,←bump_add]
      exact away (Bool.eq_false_iff.mpr rd) _ (by omega)
  refine ⟨⟨⟨ready,rfl,wide _ _,?_⟩,?_,preserved_regs s p w chunk⟩,?_,?_,?_⟩
  · intro x hx
    have atX := src.text x hx
    refine ⟨atX.1, (eq x.1 (fun rd i hi => (sep rd).text i hi x hx)).trans atX.2⟩
  · change ((Vector.set s.GPR 0 w)[0]).setWidth 64 = w
    simp
  · intro x slot
    have data : DataReadable s x 8 := slot.elim
      (fun hx => hx.symm ▸ req.frame.pop) (fun hx => hx.symm ▸ req.frame.ret)
    have same (j : Nat) (lt : j < 8) :=
      eq (bump x j) (fun rd i hi => (sep rd).stack i hi x slot j lt)
    refine ⟨⟨data.low,data.mem.1,fun i hi => ?_⟩,?_⟩
    · change (PhysicalMemory.read t.external (bump x i)).isSome = true
      rw [same i hi]
      exact data.mem.2 i hi
    · apply memLoad_congr
      intro i hi
      exact congrArg (fun o : Option UInt8 => o.getD 0) (same i hi)
  · intro i hi
    apply fx.other trial
    intro j hj
    cases wr : p.writes
    · rw [wr,ite_eq_right (by decide)] at hi
      simp only [buffer,wr,Bool.false_eq_true,↓reduceIte] at hj
      rw [req.trap.regs.buf,←bump_add]
      intro clash
      have vals := congrArg BitVec.toNat clash
      rw [advanced sp (by omega),advanced sp (by omega)] at vals
      omega
    · simp [buffer,wr] at hj
  · intro rd
    have h := placed_bytes trial a s.external.ram
    simpa only [returned,buffer,rd,Bool.false_eq_true,↓reduceIte] using h

end JobChannel.Startup.Virtual
