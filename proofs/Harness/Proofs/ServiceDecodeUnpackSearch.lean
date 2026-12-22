import Harness.Proofs.ServiceDecodeUnpackKey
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
variable [Separate σ] [StackModel σ]

omit [StackModel σ] in
theorem keyNext (p : KeyScan s t 0x44a6 i k) (hk : k < 20) :
    ∃ u, KeyScan s u (if k+1 = 20 then 0x44b3 else 0x4493) i (k+1) ∧
      u.external = t.external := by
  obtain ⟨a,ha,ga⟩ := x44a6 p.site.start
  rw [p.index,rowStep] at ga
  obtain ⟨b,hb,gb⟩ := x44a9 ha
  have addr : gpr a 13 = pcAt (keyAt k) := by rw [ga]; exact p.name
  rw [addr,nextKey] at gb
  obtain ⟨c,hc,gc,fc⟩ := x44ad hb
  obtain ⟨d,hd,gd⟩ := x44b1 hc
  have n : gpr b 3 = BitVec.ofNat 64 (k+1) := by rw [gb,ga]; rfl
  have br : (if cond c 5 then 0x4493 else 0x44b3 : Nat) =
      (if k+1 = 20 then 0x44b3 else 0x4493) := by
    rw [fc,n]
    split <;> split
    · next h eq => rw [eq] at h; contradiction
    · rfl
    · rfl
    · next h ne =>
      have eq : (BitVec.ofNat 64 (k+1)) ≠ 0x14 := by
        intro e
        have v := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at v
        exact ne v
      rw [beq_eq_false_iff_ne.mpr eq] at h
      contradiction
  rw [br] at hd
  have pd := p.toAt.later hd (by rw [gd,gc,gb,ga]; rfl) (by rw [gd,gc,gb,ga]; rfl)
  refine ⟨d,⟨pd,?_,?_,?_,?_,?_⟩,hd.mem⟩
  · rw [dword,gd,gc,gb,ga]; exact p.row
  · rw [gd,gc,gb,ga]; exact p.strings
  · rw [gd,gc,gb,ga]; exact p.offset
  · rw [gd,gc,n]
  · rw [gd,gc,gb]; rfl

def keyPC (k : Nat) := if k = 20 then 0x44b3 else 0x4516

theorem keyLoop {fuel : Nat} (p : KeyScan s t 0x4493 i k) (row : KeyRow s.external i bs)
    (hk : k < 20) (bound : k + fuel = 20) :
    ∃ u, KeyScan s u (keyPC (search key bs fuel k)) i (search key bs fuel k) ∧
      Changed t.external u.external (nested s) := by
  induction fuel generalizing t k with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨a,pa,d,eq⟩ := compareKey p row hk
    obtain ⟨b,hb,gb,fb⟩ := x44a2 pa.site.start
    obtain ⟨c,hc,gc⟩ := x44a4 hb
    rw [fb] at hc
    have q : KeyScan s c (if dword a 0 == 0 then 0x4516 else 0x44a6) i k :=
      ⟨pa.toAt.later hc (by rw [gc,gb]) (by rw [gc,gb]),
        by rw [dword,gc,gb]; exact pa.row,by rw [gc,gb]; exact pa.strings,
        by rw [gc,gb]; exact pa.offset,by rw [gc,gb]; exact pa.index,
        by rw [gc,gb]; exact pa.name⟩
    rw [search]
    by_cases hit : bs = key k
    · rw [eq.mpr hit,beq_self_eq_true] at q
      rw [ite_eq_left hit,keyPC,ite_eq_right (by omega)]
      exact ⟨c,q,hc.mem.symm ▸ d⟩
    rw [ite_eq_right hit]
    rw [beq_eq_false_iff_ne.mpr (fun e => hit (eq.mp e))] at q
    obtain ⟨e,pe,me⟩ := keyNext q hk
    have delta : Changed t.external e.external (nested s) := by rw [me,hc.mem]; exact d
    by_cases endOfKeys : k+1 = 20
    · have : fuel = 0 := by omega
      rw [this,search,keyPC,ite_eq_left endOfKeys]
      rw [ite_eq_left endOfKeys] at pe
      exact ⟨e,pe,delta⟩
    rw [ite_eq_right endOfKeys] at pe
    obtain ⟨u,pu,du⟩ := ih pe (by omega) (by omega)
    exact ⟨u,pu,delta.trans du⟩

end Fields
end JobChannel.HTTPS.Agent.ServiceElf.Decode
