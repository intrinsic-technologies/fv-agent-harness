import Harness.Proofs.ServiceDecodeBatchAppend
import Harness.Proofs.ServiceDecodePartsOps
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

variable {items : List Item} {item : Item} {num : Nat}

namespace Parts
variable {mode : Bool} {obj addr : Nat} {f : Fields.Index} {expected : Bytes}

def scratch (s : X86.State σ) (j : Nat) := (stackPtr s).toNat ≤ j+264 ∧ j+48 < (stackPtr s).toNat
def nested (s : X86.State σ) (j : Nat) := (stackPtr s).toNat ≤ j+264 ∧ j+152 < (stackPtr s).toNat
def touched (s ancestor : X86.State σ) (j : Nat) := scratch s j ∨ BatchArea ancestor j
def writes (s ancestor : X86.State σ) (j : Nat) := Spills s 33 j ∨ BatchArea ancestor j

structure Args (s ancestor : X86.State σ) : Prop extends CalleeArgs s where
  ro : Constants s.external
  depth : 0x103ef1110 ≤ (stackPtr s).toNat
  parent : ReplyArgs ancestor
  above : (stackPtr s).toNat+8 ≤ (frameAt ancestor 480).toNat

structure At (s t ancestor : X86.State σ) (pc : Nat) : Prop where
  args : Args s ancestor
  ready : ReadyToStep t
  rip : t.RIP = pcAt pc
  wide : 0x100100000 ≤ memoryLimit σ
  path : Walk s t
  delta : Changed (savedMemory s 6) t.external (touched s ancestor)
  bp : gpr t 5 = slotSP s 1
  sp : stackPtr t = slotSP s 6 - 104

structure Returned (s t ancestor : X86.State σ) (x : BitVec 32) : Prop where
  result : Back s t t.external (x.setWidth 64)
  delta : Changed s.external t.external (writes s ancestor)

theorem Args.localNat (h : Args s ancestor) (k : Nat) (le : k ≤ 144) :
    (frameAt s k).toNat = (stackPtr s).toNat - 8 - k := by
  have := h.depth
  have v : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have eq := h.room.sp 1 (by decide)
  rw [frameAt,← BitVec.sub_eq_add_neg,sub_nat (by omega),v,eq]

theorem Args.area (h : Args s ancestor) (k : Nat) (le : k ≤ 144) : Area (frameAt s k) 8 := by
  have := h.depth
  have := h.room.2
  have := h.localNat k le
  exact .inr (.inl (by omega))

theorem At.spNat (p : At s t ancestor pc) : (stackPtr t).toNat = (stackPtr s).toNat - 152 := by
  have := p.args.depth
  have eq := p.args.room.sp 6 (by decide)
  rw [p.sp,sub_nat (by change 104 ≤ _; omega),eq]
  change _ - 104 = _
  omega

theorem At.later (p : At s t ancestor pc) (q : Cursor partsCode t u j)
    (bp : gpr u 5 = gpr t 5) (sp : gpr u 4 = gpr t 4) : At s u ancestor j :=
  ⟨p.args,q.ready,q.rip,p.wide,p.path.join q.path,q.mem.symm ▸ p.delta,
    bp.trans p.bp,sp.trans p.sp⟩

theorem At.frame (p : At s t ancestor pc) (n : Nat) :
    gpr t 5 + (-BitVec.ofNat 64 n) = frameAt s n := by rw [p.bp]; rfl

variable [Separate σ]

theorem At.total (p : At s t ancestor pc) : Changed s.external t.external (writes s ancestor) :=
  ((changeSaved p.args.room 6 (by decide)).widen
    (by intro j h; left; unfold Spills at *; omega)).trans
    (p.delta.widen (by unfold touched writes Spills scratch BatchArea; intros; omega))

theorem At.loaded (p : At s t ancestor pc) : Loaded t.external :=
  p.total.live p.args.loaded

theorem At.site (p : At s t ancestor pc) : Binary.Site partsCode t pc :=
  ⟨p.ready,p.rip,p.wide,p.loaded.code partsFound⟩

theorem At.constants (p : At s t ancestor pc) : Constants t.external := by
  have := p.args.depth
  have := p.args.parent.depth
  have := p.args.parent.localNat 480 (by decide)
  have := p.args.above
  exact p.args.ro.move p.total (by unfold writes Spills BatchArea; intros; omega)

theorem At.pushRoom (p : At s t ancestor pc) : DataWritable t (pushAddr t) 8 := by
  have := p.args.depth
  have := p.args.room.2
  have := p.args.parent.depth
  have := p.args.parent.localNat 480 (by decide)
  have := p.args.above
  have := p.spNat
  have eq : (pushAddr t).toNat = (stackPtr t).toNat-8 := sub_nat (by change 8 ≤ _; omega)
  exact p.loaded.write (.inr (.inl (by omega)))

theorem At.table (p : At s t ancestor pc) (small : i ≤ 65536) (field : k ≤ 16) :
    memLoad t.external (cell i k) 32 = memLoad s.external (cell i k) 32 := by
  have := cell_nat small field
  have := p.args.parent.depth
  have := p.args.parent.localNat 480 (by decide)
  have := p.args.above
  have := p.args.depth
  exact p.total.load _ _ (by omega) (by unfold writes Spills BatchArea; intros; omega)

variable [StackModel σ]

theorem finish {val : BitVec 32} (p : At s t ancestor 0x48a4) (eq : dword t 15 = val) :
    ∃ u, Returned s u ancestor val ∧ u.external = t.external := by
  obtain ⟨a,ha,ga⟩ := x48a4 p.site.start
  obtain ⟨b,hb,gb⟩ := x48a7 ha
  have endState : Exiting partsCode s b 0x48ab 6 t.external (val.setWidth 64) := by
    refine ⟨hb.toSite,p.path.join hb.path,hb.mem,?_,by intros; omega,?_⟩
    · change gpr b 4 = _
      rw [gb,ga]
      change stackPtr t + 104 = _
      rw [p.sp,BitVec.sub_add_cancel]
    · rw [gb,ga,eq]; rfl
  have layout := restore p.args.room p.args.loaded p.args.target p.delta
    (by have := p.args.above; have := p.args.parent.depth; have := p.args.parent.localNat 480 (by decide); unfold touched scratch BatchArea; intros; omega)
  obtain ⟨u,r⟩ := partsRestore layout endState
  exact ⟨u,⟨by rw [r.mem]; exact r,r.mem.symm ▸ p.total⟩,r.mem⟩

end Parts
end JobChannel.HTTPS.Agent.ServiceElf.Decode
