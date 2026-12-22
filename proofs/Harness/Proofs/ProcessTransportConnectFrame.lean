import Harness.Proofs.ProcessTransportConnectPoll
import Harness.Proofs.ProcessTransportConnectRoute

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {root s t u a b : X86.State σ} {j n : Nat} {vs : List Word} {pad : Word}
    {cfg : FilterConfig} {z : Socket} {env : Environment σ} {value : Clock.Reading}

theorem ConnectContext.initial (r : RandomBack env root a b s n vs)
    (h : SeedResult s t) (high : globalEnd+328 ≤ (stackPtr root).toNat) :
    ConnectContext root t ∧ (stackPtr t).toNat + 40 = (stackPtr root).toNat := by
  have dep := r.depth
  have sp : stackPtr t = stackPtr s := h.regs 4 (by decide)
  have room := (stackPtr root).isLt
  refine ⟨⟨?_,(h.regs 12 (by decide)).trans
    (r.saved 12 (by decide) (by decide) (by decide) (by decide)),
    (h.regs 13 (by decide)).trans (r.saved 13 (by decide) (by decide) (by decide) (by decide)),
    (ConnectWrites.stack r.delta (by omega) (Nat.le_refl _)).join (h.protect (by omega))⟩,
    by rw [sp,dep]⟩
  apply BitVec.eq_of_toNat_eq
  rw [sp,BitVec.toNat_add_of_lt] <;> simp only [show (40 : Word).toNat = 40 by rfl] <;> omega

theorem ConnectContext.clock (h : ConnectContext root s)
    (depth : (stackPtr s).toNat+40 = (stackPtr root).toNat)
    (room : globalEnd+328 ≤ (stackPtr root).toNat)
    (back : CertClockBack env s a b t j n vs value) :
    ConnectContext root t ∧ (stackPtr t).toNat + 40 = (stackPtr root).toNat :=
  ⟨h.callee back.sp back.saved (.stack back.delta (by omega) (Nat.le_refl _)) (by omega),
    by rw [back.sp,depth]⟩

abbrev closeSaved (root : X86.State σ) (pad : Word) (vs : List Word) : List Word :=
  pad :: gpr root 3 :: gpr root 5 :: pcAt 0x1878 :: vs

structure CloseContext (root s : X86.State σ) : Prop where
  depth : (stackPtr s).toNat + 24 = (stackPtr root).toNat
  room : globalEnd + 288 ≤ (stackPtr s).toNat
  keep : ∀ j ∈ preserved, j ≠ 3 → j ≠ 5 → gpr s j = gpr root j
  writes : ConnectWrites root s (stackPtr root).toNat

theorem CloseContext.initial [StackModel σ] [Separate σ] (h : CloseWait root cfg z)
    (p : Fr root 0xba6 39 vs) (high : globalEnd+312 ≤ (stackPtr root).toNat)
    (live : memLoad root.external Global.state 32 ≠ 4) :
    ∃ t pad, CertWalk root t ∧ CloseWait t cfg z ∧ CloseContext root t ∧
      Fr t 0xbba 36 (pad :: gpr root 3 :: gpr root 5 :: vs) := by
  obtain ⟨t,pad,path,wait,frame,depth,d,k⟩ := h.start (n := 36) p live
  refine ⟨t,pad,path,wait,⟨depth,by omega,?_,.stack d (by omega) (Nat.le_refl _)⟩,frame⟩
  intro j mem ne3 ne5
  have free : ∀ r ∈ preserved, r ≠ 5 → r ∉ ([0,4,5] : List Reg) := by decide
  exact k j (free j mem ne5)

theorem CloseContext.advance (h : CloseContext root s) (sp : stackPtr t = stackPtr s)
    (callee : ∀ j ∈ preserved, j ≠ 3 → j ≠ 5 → gpr t j = gpr s j)
    (writes : ConnectWrites s t (stackPtr s).toNat) : CloseContext root t := by
  have depth := h.depth
  exact ⟨by rw [sp,depth],by rw [sp]; exact h.room,
    fun j ok x y => (callee j ok x y).trans (h.keep j ok x y),
    h.writes.join (writes.widen (by omega))⟩

theorem CloseContext.callee (h : CloseContext root s) (sp : stackPtr t = stackPtr s)
    (k : Kept s t) (writes : ConnectWrites s t (stackPtr s).toNat) :
    CloseContext root t :=
  h.advance sp (fun j ok _ _ => k j ok) writes

theorem CloseContext.same (h : CloseContext root s) (mem : t.external = s.external)
    (regs : gpr t = gpr s) : CloseContext root t :=
  h.advance (congrFun regs 4) (fun j _ _ _ => congrFun regs j) (.same mem)

theorem CloseContext.clock (h : CloseContext root s)
    (back : CertClockBack env s a b t j n vs value) : CloseContext root t :=
  h.callee back.sp back.saved (.stack back.delta (by have := h.room; omega) (Nat.le_refl _))

theorem CloseContext.finish [StackModel σ] [Separate σ] (h : CloseContext root s)
    (f : Fr s 0xc11 n (closeSaved root pad vs)) (access : GlobalAccess s)
    (tx : memLoad s.external Global.net_stats 64 = BitVec.ofNat 64 z.frames.length)
    (online : z.phase = .online) (ok : Reach cfg z) :
    ∃ t, RetiredSocket s t cfg z (pcAt 0x1878) ∧ CertWalk s t ∧
      stackPtr t = stackPtr root + 8 ∧ Kept root t ∧
      ConnectWrites root t (stackPtr root).toNat := by
  obtain ⟨t,d,sp,bx,bp,k⟩ := finalClose f (Nat.lt_of_lt_of_le (by decide) f.wide)
    access tx online ok
  have depth := h.depth
  have room := h.room
  have bound := (stackPtr root).isLt
  have eq : stackPtr s + 24 = stackPtr root := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add_of_lt] <;> simp only [show (24 : Word).toNat = 24 by rfl] <;> omega
  refine ⟨t,d,d.cert rfl,by rw [sp,← eq,BitVec.add_assoc]; rfl,?_,
    h.writes.join (d.protect (by omega))⟩
  intro j mem
  by_cases x : j = 3
  · subst j; exact bx
  by_cases y : j = 5
  · subst j; exact bp
  have free : ∀ r ∈ preserved, r ≠ 3 → r ≠ 5 → r ∉ ([4,3,5] : List Reg) := by decide
  exact (k j (free j mem x y)).trans (h.keep j mem x y)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
