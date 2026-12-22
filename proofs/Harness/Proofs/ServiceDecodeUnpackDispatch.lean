import Harness.Proofs.ServiceDecodeUnpackMeta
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
variable {bits : BitVec 32} {ks : List Nat}

def route (obj k : Nat) : Nat :=
  if k = 20 then (if obj = 1 then 0x44c4 else 0x45d1)
  else if obj = 1 ∧ k = 17 then 0x44c4 else 0x453f

variable [Separate σ] [StackModel σ]

theorem dispatch {obj : Nat} (p : KeyScan s t (keyPC k) i k)
    (saved : field32 t.external (frameAt s 56) obj) (small : obj ≤ 65536) (hk : k ≤ 20) :
    ∃ u, KeyScan s u (route obj k) i k ∧ gpr u 6 = values ∧ u.external = t.external := by
  have addr := p.frame 56
  have area := p.args.area 56 (by decide)
  have rd : DataReadable t (gpr t 5 + (-56#64)) 4 :=
    p.loaded.read (addr.symm ▸ (show Area (frameAt s 56) 4 by unfold Area at *; omega))
  unfold field32 at saved
  unfold route
  by_cases noneLeft : k = 20
  · have q : KeyScan s t 0x44b3 i k := by simpa only [keyPC,ite_eq_left noneLeft] using p
    obtain ⟨a,ha,ga,fa⟩ := x44b3 q.site.start rd
    rw [addr,saved,show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,beq32 (by omega) (by decide)] at fa
    obtain ⟨b,hb,gb,fb⟩ := x44b7 ha
    obtain ⟨c,hc,gc⟩ := x44be hb
    rw [fb,fa] at hc
    have br : (if !(obj == 1) then 0x45d1 else 0x44c4 : Nat) =
        (if obj = 1 then 0x44c4 else 0x45d1) := by
      by_cases ho : obj = 1
      · rw [ho]; rfl
      rw [beq_eq_false_iff_ne.mpr ho,ite_eq_right ho]; rfl
    rw [br] at hc
    rw [ite_eq_left noneLeft]
    have pc := p.toAt.later hc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
    refine ⟨c,⟨pc,?_,?_,?_,?_,?_⟩,?_,hc.mem⟩
    · rw [dword,gc,gb,ga]; exact p.row
    · rw [gc,gb,ga]; exact p.strings
    · rw [gc,gb,ga]; exact p.offset
    · rw [gc,gb,ga]; exact p.index
    · rw [gc,gb,ga]; exact p.name
    · rw [gc,gb,ga]; rfl
  rw [ite_eq_right noneLeft]
  have q : KeyScan s t 0x4516 i k := by simpa only [keyPC,ite_eq_right noneLeft] using p
  obtain ⟨a,ha,ga,fa⟩ := x4516 q.site.start rd
  rw [addr,saved,show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,beq32 (by omega) (by decide)] at fa
  obtain ⟨b,hb,gb⟩ := x451a ha
  rw [fa] at hb
  have idx : dword b 3 = BitVec.ofNat 32 k := by rw [dword,gb,ga,p.index,u32_narrow]
  have no : (BitVec.ofNat 32 k == 0x14) = false := by
    rw [show (0x14 : BitVec 32) = BitVec.ofNat 32 20 from rfl,beq32 (by omega) (by decide)]
    exact beq_eq_false_iff_ne.mpr noneLeft
  by_cases root : obj = 1
  · rw [beq_iff_eq.mpr root] at hb
    obtain ⟨c,hc,gc,fc⟩ := x451c hb
    obtain ⟨d,hd,gd,fd⟩ := x451f hc
    obtain ⟨e,he,ge⟩ := x4526 hd
    rw [fd,fc,idx,no] at he
    obtain ⟨f,hf,gf,ff⟩ := x4528 he
    obtain ⟨g,hg,gg⟩ := x452b hf
    have idx' : dword e 3 = BitVec.ofNat 32 k := by rw [dword,ge,gd,gc]; exact idx
    rw [ff,idx',show (0x11 : BitVec 32) = BitVec.ofNat 32 17 from rfl,
      beq32 (by omega) (by decide)] at hg
    by_cases txt : k = 17
    · rw [beq_iff_eq.mpr txt] at hg
      rw [ite_eq_left ⟨root,txt⟩]
      have pg := p.toAt.later hg (by rw [gg,gf,ge,gd,gc,gb,ga]; rfl) (by rw [gg,gf,ge,gd,gc,gb,ga]; rfl)
      refine ⟨g,⟨pg,?_,?_,?_,?_,?_⟩,?_,hg.mem⟩
      · rw [dword,gg,gf,ge,gd,gc,gb,ga]; exact p.row
      · rw [gg,gf,ge,gd,gc,gb,ga]; exact p.strings
      · rw [gg,gf,ge,gd,gc,gb,ga]; exact p.offset
      · rw [gg,gf,ge,gd,gc,gb,ga]; exact p.index
      · rw [gg,gf,ge,gd,gc,gb,ga]; exact p.name
      · rw [gg,gf,ge,gd,gc,gb,ga]; rfl
    rw [beq_eq_false_iff_ne.mpr txt] at hg
    rw [ite_eq_right (fun h => txt h.2)]
    obtain ⟨r,hr,gr⟩ := x452d hg
    have pr := p.toAt.later hr (by rw [gr,gg,gf,ge,gd,gc,gb,ga]; rfl) (by rw [gr,gg,gf,ge,gd,gc,gb,ga]; rfl)
    refine ⟨r,⟨pr,?_,?_,?_,?_,?_⟩,?_,hr.mem⟩
    · rw [dword,gr,gg,gf,ge,gd,gc,gb,ga]; exact p.row
    · rw [gr,gg,gf,ge,gd,gc,gb,ga]; exact p.strings
    · rw [gr,gg,gf,ge,gd,gc,gb,ga]; exact p.offset
    · rw [gr,gg,gf,ge,gd,gc,gb,ga]; exact p.index
    · rw [gr,gg,gf,ge,gd,gc,gb,ga]; exact p.name
    · rw [gr,gg,gf,ge,gd,gc,gb,ga]; rfl
  rw [beq_eq_false_iff_ne.mpr root] at hb
  rw [ite_eq_right (fun h => root h.1)]
  obtain ⟨c,hc,gc,fc⟩ := x452f hb
  obtain ⟨d,hd,gd,fd⟩ := x4532 hc
  obtain ⟨e,he,ge⟩ := x4539 hd
  rw [fd,fc,idx,no] at he
  have pe := p.toAt.later he (by rw [ge,gd,gc,gb,ga]; rfl) (by rw [ge,gd,gc,gb,ga]; rfl)
  refine ⟨e,⟨pe,?_,?_,?_,?_,?_⟩,?_,he.mem⟩
  · rw [dword,ge,gd,gc,gb,ga]; exact p.row
  · rw [ge,gd,gc,gb,ga]; exact p.strings
  · rw [ge,gd,gc,gb,ga]; exact p.offset
  · rw [ge,gd,gc,gb,ga]; exact p.index
  · rw [ge,gd,gc,gb,ga]; exact p.name
  · rw [ge,gd,gc,gb,ga]; rfl

end Fields
end JobChannel.HTTPS.Agent.ServiceElf.Decode
