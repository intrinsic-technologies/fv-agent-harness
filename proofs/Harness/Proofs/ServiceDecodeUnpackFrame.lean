import Harness.Proofs.ServiceDecodeKeys
import Harness.Proofs.ServiceDecodeResult
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
variable {seen : List Bytes} {opt : Option Bytes} {v : Nat}

namespace Fields

def scratch (s : X86.State σ) (j : Nat) := (stackPtr s).toNat ≤ j+104 ∧ j+48 < (stackPtr s).toNat
def nested (s : X86.State σ) (j : Nat) := (stackPtr s).toNat ≤ j+104 ∧ j+88 < (stackPtr s).toNat
def touched (s : X86.State σ) (j : Nat) := scratch s j ∨ SpanAt (gpr s 6) 80 j
def writes (s : X86.State σ) (j : Nat) := Spills s 13 j ∨ SpanAt (gpr s 6) 80 j

structure Args (s : X86.State σ) : Prop extends CalleeArgs s where
  ro : Constants s.external
  depth : 0x103ef1070 ≤ (stackPtr s).toNat
  above : (stackPtr s).toNat+8 ≤ (gpr s 6).toNat
  top : (gpr s 6).toNat+80 ≤ 0x103ff0000

structure At (s t : X86.State σ) (pc : Nat) : Prop where
  args : Args s
  ready : ReadyToStep t
  rip : t.RIP = pcAt pc
  wide : 0x100100000 ≤ memoryLimit σ
  path : Walk s t
  delta : Changed (savedMemory s 6) t.external (touched s)
  bp : gpr t 5 = slotSP s 1
  sp : stackPtr t = slotSP s 6 - 40

structure Returned (s t : X86.State σ) (x : BitVec 32) : Prop where
  result : Back s t t.external (x.setWidth 64)
  delta : Changed s.external t.external (writes s)

theorem Args.localNat (h : Args s) (k : Nat) (le : k ≤ 80) :
    (frameAt s k).toNat = (stackPtr s).toNat - 8 - k := by
  have := h.depth
  have v : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have eq := h.room.sp 1 (by decide)
  rw [frameAt,← BitVec.sub_eq_add_neg,sub_nat (by omega),v,eq]

theorem Args.area (h : Args s) (k : Nat) (le : k ≤ 80) : Area (frameAt s k) 8 := by
  have := h.depth
  have := h.room.2
  have := h.localNat k le
  exact .inr (.inl (by omega))

theorem At.spNat (p : At s t pc) : (stackPtr t).toNat = (stackPtr s).toNat - 88 := by
  have := p.args.depth
  have eq := p.args.room.sp 6 (by decide)
  rw [p.sp,sub_nat (by change 40 ≤ _; omega),eq]
  change _ - 40 = _
  omega

theorem At.later (p : At s t pc) (q : Cursor unpackCode t u j)
    (bp : gpr u 5 = gpr t 5) (sp : gpr u 4 = gpr t 4) : At s u j :=
  ⟨p.args,q.ready,q.rip,p.wide,p.path.join q.path,q.mem.symm ▸ p.delta,
    bp.trans p.bp,sp.trans p.sp⟩

theorem At.frame (p : At s t pc) (n : Nat) :
    gpr t 5 + (-BitVec.ofNat 64 n) = frameAt s n := by rw [p.bp]; rfl

variable [Separate σ]

theorem At.total (p : At s t pc) : Changed s.external t.external (writes s) :=
  ((changeSaved p.args.room 6 (by decide)).widen
    (by intro j h; left; unfold Spills at *; omega)).trans
    (p.delta.widen (by unfold touched writes Spills scratch SpanAt; intros; omega))

theorem At.loaded (p : At s t pc) : Loaded t.external :=
  p.total.live p.args.loaded

theorem At.site (p : At s t pc) : Binary.Site unpackCode t pc :=
  ⟨p.ready,p.rip,p.wide,p.loaded.code unpackFound⟩

theorem At.constants (p : At s t pc) : Constants t.external := by
  have := p.args.depth
  have := p.args.above
  exact p.args.ro.move p.total (by unfold writes Spills SpanAt; intros; omega)

theorem At.pushRoom (p : At s t pc) : DataWritable t (pushAddr t) 8 := by
  have := p.args.depth
  have := p.args.top
  have := p.args.above
  have := p.spNat
  have eq : (pushAddr t).toNat = (stackPtr t).toNat-8 := sub_nat (by change 8 ≤ _; omega)
  exact p.loaded.write (.inr (.inl (by omega)))

theorem At.table (p : At s t pc) (small : i ≤ 65536) (field : k ≤ 16) :
    memLoad t.external (cell i k) 32 = memLoad s.external (cell i k) 32 := by
  have := cell_nat small field
  have := p.args.above
  have := p.args.depth
  exact p.total.load _ _ (by omega) (by unfold writes Spills SpanAt; intros; omega)

theorem At.store (p : At s t pc) (w : PutBlock t u j (frameAt s k) x)
    (lo : 48 ≤ k) (hi : k ≤ 80) :
    At s u j ∧ Changed t.external u.external (SpanAt (frameAt s k) 8) ∧
      memLoad u.external (frameAt s k) 64 = x := by
  have := p.args.localNat k hi
  have := p.args.depth
  have := p.args.room.2
  have ch : Changed t.external u.external (SpanAt (frameAt s k) 8) := by
    rw [w.mem]; exact change _ _ _ (by omega)
  refine ⟨⟨p.args,w.ready,w.rip,p.wide,p.path.join (walk_one w.next),
    p.delta.trans (ch.widen (by intro l h; left; unfold scratch; unfold SpanAt at h; omega)),
    by rw [w.regs]; exact p.bp,by change gpr u 4 = _; rw [w.regs]; exact p.sp⟩,ch,?_⟩
  rw [w.mem]; exact p.loaded.self (s := t) _ _ (p.args.area k hi) (by decide) (by decide)

variable [StackModel σ]

theorem finish {val : BitVec 32} (p : At s t 0x45d4) (eq : dword t 12 = val) :
    ∃ u, Returned s u val ∧ u.external = t.external := by
  obtain ⟨a,ha,ga⟩ := x45d4 p.site.start
  obtain ⟨b,hb,gb⟩ := x45d7 ha
  have endState : Exiting unpackCode s b 0x45db 6 t.external (val.setWidth 64) := by
    refine ⟨hb.toSite,p.path.join hb.path,hb.mem,?_,by intros; omega,?_⟩
    · change gpr b 4 = _
      rw [gb,ga]
      change stackPtr t + 40 = _
      rw [p.sp,BitVec.sub_add_cancel]
    · rw [gb,ga,eq]; rfl
  have layout := restore p.args.room p.args.loaded p.args.target p.delta
    (by have := p.args.above; unfold touched scratch SpanAt; intros; omega)
  obtain ⟨u,r⟩ := unpackRestore layout endState
  exact ⟨u,⟨by rw [r.mem]; exact r,r.mem.symm ▸ p.total⟩,r.mem⟩

end Fields
end JobChannel.HTTPS.Agent.ServiceElf.Decode
