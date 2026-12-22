import Harness.Proofs.ServiceMainRequest

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace JobChannel.HTTPS.Agent.ServiceElf.Code
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate
open JobChannel.CoreTransfer hiding Path
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open ServiceElf.Http.Cpu
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ} {i j : Nat}
open Launch.Machine (srcEnd srcAddr dstEnd dstAddr textEnd)
open _root_.JobChannel.Harness
variable [DataModel σ] {root a b : X86.State σ} {key : Option Bytes}
  {loop : Main.Loop} {book : History.State} {bs xs : Bytes} {env : Secure.Environment σ}
  {n d len : Nat}
variable {v : Clock.Reading}

theorem Request.afterClock (h : Request root s key loop xs)
    (tick : ClockTick env s t 0x4a95 v) (saved : Kept s t) : Request root t key loop xs := by
  have bp := saved 5 (by decide)
  have high := h.ctx.base.high
  have dist := h.ctx.base.dist
  have len := h.range.2
  have cut : 0x100fe7db0 ≤ srcEnd := by decide
  exact ⟨h.ctx.stackWrite tick.delta tick.here.mapped tick.sp bp (by omega) (by omega),
    h.locals.move h.ctx bp (.ofChange tick.delta (Nat.le_refl _)),
    (saved 15 (by decide)).trans h.query,by rw [saved.d 12 (by decide),h.len],
    h.range,tick.delta.resident h.data (by change 0x100de7db0 + _ ≤ _; omega)
      (by have := (stackPtr s).isLt; omega),
    (saved.d 14 (by decide)).trans h.cap,(saved 13 (by decide)).trans h.status⟩

omit [Bindings] in
theorem allowed (k : Option Bytes) (now began : Nat) :
    Main.checkTime k.isSome began now = true ↔
    (began ≤ now ∧ flagByte (blocked k began) = 0) := by
  cases k <;> by_cases h : began = 0 <;>
    simp [Main.checkTime,blocked,flagByte,h]

theorem Request.guard [StackModel σ] (h : Request root s key loop xs) (here : At s 0x4a95) :
    ∃ t, Walk s t ∧ Request root t key loop xs ∧
    At t (if Main.checkTime key.isSome loop.began (gpr s 0).toNat then 0x4ab5 else 0x4bf6) := by
  obtain ⟨a,pa,_,ka⟩ := elapsed here
    (h.ctx.localPerm (n := 64) (len := 8) (by decide)).1
    (h.ctx.localPerm (n := 41) (len := 1) (by decide)).1 h.locals.unavailable
  have ra := h.path pa ka (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [h.locals.time,h.locals.unavailable] at pa
  simp only [allowed]
  split at pa
  · rename_i good
    rw [ite_eq_left good]
    obtain ⟨t,pt,gt,_⟩ := (pa.toAt.start).plain (op := op4aa8 pa.toAt.wide) 0x4ab5
      (pinned4aa8 pa.toAt.wide) pa.toAt.ip rfl rfl
    have kt : Keep a t [0] := by intro i _; rw [gt]
    exact ⟨t,pa.walk.join pt.walk,
      ra.path pt kt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),pt.toAt⟩
  · rename_i fail
    rw [ite_eq_right fail]
    exact ⟨a,pa.walk,ra,pa.toAt⟩

end JobChannel.HTTPS.Agent.ServiceElf.Code
