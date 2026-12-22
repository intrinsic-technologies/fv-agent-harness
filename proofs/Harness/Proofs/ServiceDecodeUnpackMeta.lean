import Harness.Proofs.ServiceDecodeUnpackTools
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

structure Member where
  index : Nat
  name : Bytes
  kind : Nat
  children : List Nat

def Member.accepted (v : Member) : Bool :=
  if v.name = literal "tools" then (v.kind == 2) && v.children.all (· == 1)
  else extraAllowed v.name v.kind

structure Matches (m : σ) (i j : Nat) (v : Member) : Prop where
  index : i = v.index
  row : KeyRow m i v.name
  header : Header m i j v.kind
  children : v.kind = 2 → Children m j (i+1) v.children

variable {v : Member}
variable [Separate σ] [StackModel σ]

theorem checkTools (p : At s t 0x4552) (h : Matches s.external i j v)
    (saved : (memLoad t.external (frameAt s 48) 64).setWidth 32 = bits)
    (offset : memLoad t.external (frameAt s 64) 64 = rowIndex i)
    (strings : gpr t 14 = decoded) (pos : dword t 15 = BitVec.ofNat 32 i)
    (row : gpr t 3 = cell i 0) :
    ∃ u, Pass s u bits ((v.kind == 2) && v.children.all (· == 1)) ∧ u.external = t.external := by
  have small := h.row.small
  have := h.header.small
  have addr : gpr t 3 + 0 = cell i 0 := by
    rw [row,show (0 : Word) = 0#64 from rfl,BitVec.add_zero]
  obtain ⟨a,ha,ga,fa⟩ := x4552 p.site.start
    (p.loaded.read (addr.symm ▸ cell_area small (by decide)))
  rw [addr,p.table small (by decide),show memLoad _ _ 32 = _ from h.header.tag,
    show (2 : BitVec 32) = BitVec.ofNat 32 2 from rfl,beq32 (by omega) (by decide)] at fa
  obtain ⟨b,hb,gb⟩ := x4555 ha
  rw [fa] at hb
  have pb := p.later hb (by rw [gb,ga]) (by rw [gb,ga])
  by_cases arr : v.kind = 2
  · rw [show (v.kind == 2) = true from beq_iff_eq.mpr arr] at pb ⊢
    obtain ⟨u,pu,mu⟩ := childStart (bits := bits) pb h.header (h.children arr)
      (by rw [hb.mem]; exact saved) (by rw [hb.mem]; exact offset)
      (by rw [gb,ga]; exact strings) (by rw [dword,gb,ga]; exact pos)
    rw [Bool.true_and]
    exact ⟨u,pu,mu.trans hb.mem⟩
  rw [beq_eq_false_iff_ne.mpr arr] at pb ⊢
  exact ⟨b,pb,hb.mem⟩

structure MetaAt (s t : X86.State σ) (pc i : Nat) (bs : Bytes) : Prop extends At s t pc where
  row : gpr t 3 = cell i 0
  strings : gpr t 14 = decoded
  pos : dword t 15 = BitVec.ofNat 32 i
  name : CText s.external (gpr t 13) bs

theorem compareTools (p : KeyScan s t 0x44c4 i k) (h : KeyRow s.external i bs)
    (offset : memLoad t.external (frameAt s 64) 64 = rowIndex i)
    (base : gpr t 6 = values) :
    ∃ u, MetaAt s u (if bs = literal "tools" then 0x4552 else 0x44e6) i bs ∧
      Changed t.external u.external (nested s) := by
  obtain ⟨a,ha,ga⟩ := x44c4 p.site.start (p.localRead 64 (by decide))
  rw [p.frame 64,offset] at ga
  obtain ⟨b,hb,gb⟩ := x44c8 ha
  have loc : gpr a 6 + (gpr a 0 <<< (2 : Nat)) + 0 = cell i 0 := by
    have v : gpr a 6 = values := by rw [ga]; exact base
    rw [v,ga]; rfl
  rw [loc] at gb
  have pb := p.toAt.later hb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  have addr : gpr b 12 + 0 = cell i 8 := by
    rw [show (0 : Word) = 0#64 from rfl,BitVec.add_zero,gb,ga]; exact p.offset
  obtain ⟨l,hl,off,text⟩ := h.source
  obtain ⟨c,hc,gc⟩ := x44cc pb.site.start
    (pb.loaded.read (addr.symm ▸ cell_area h.small (by decide)))
  rw [addr,pb.table h.small (by decide),show memLoad _ _ 32 = _ from off,u32_widen (by omega)] at gc
  obtain ⟨d,hd,gd⟩ := x44d0 hc
  have src : gpr c 13 + gpr c 14 = bump decoded l := by
    rw [BitVec.add_comm,gc,gb,ga]; exact congrArg (fun x => x + BitVec.ofNat 64 l) p.strings
  rw [src] at gd
  obtain ⟨e,he,ge⟩ := x44d3 hd
  obtain ⟨f,hf,gf⟩ := x44d6 he
  have pf := pb.later hf (by rw [gf,ge,gd,gc]; rfl) (by rw [gf,ge,gd,gc]; rfl)
  obtain ⟨g,w⟩ := x44dd pf.site pf.pushRoom
  obtain ⟨r,pr,delta,eq,keep⟩ := pf.strcmp w (Nat.lt_of_lt_of_le (by decide) p.wide)
    (xs := bs) (by rw [gf,ge,gd]; exact pf.text text) toolsName (by rw [gf]; rfl)
  rw [hf.mem,hb.mem] at delta
  obtain ⟨y,hy,gy,fy⟩ := x44e2 pr.site.start
  obtain ⟨u,hu,gu⟩ := x44e4 hy
  rw [fy] at hu
  have branch : (if dword r 0 == 0 then 0x4552 else 0x44e6 : Nat) =
      (if bs = literal "tools" then 0x4552 else 0x44e6) := by simp only [beq_iff_eq,eq]
  rw [branch] at hu
  have pu := pr.later hu (by rw [gu,gy]) (by rw [gu,gy])
  refine ⟨u,⟨pu,?_,?_,?_,?_⟩,hu.mem.symm ▸ delta⟩
  · rw [gu,gy,keep 3 (by decide),gf,ge,gd,gc,gb]; rfl
  · rw [gu,gy,keep 14 (by decide),gf,ge,gd,gc,gb,ga]; exact p.strings
  · rw [dword,gu,gy,keep 15 (by decide),gf,ge,gd,gc,gb,ga]; exact p.row
  · rw [gu,gy,keep 13 (by decide),gf,ge,gd]; exact text

theorem checkMetadata (p : KeyScan s t 0x44c4 i k) (h : Matches s.external i j v)
    (saved : (memLoad t.external (frameAt s 48) 64).setWidth 32 = bits)
    (offset : memLoad t.external (frameAt s 64) 64 = rowIndex i)
    (base : gpr t 6 = values) :
    ∃ u, Pass s u bits v.accepted ∧ Changed t.external u.external (nested s) := by
  obtain ⟨a,pa,da⟩ := compareTools p h.row offset base
  have maskEq := congrArg (BitVec.setWidth 32) (nestedRead p.args da (k := 48) (by decide))
  unfold Member.accepted
  by_cases hit : v.name = literal "tools"
  · rw [ite_eq_left hit] at pa ⊢
    obtain ⟨u,pu,mu⟩ := checkTools pa.toAt h (maskEq.trans saved)
      ((nestedRead p.args da (by decide)).trans offset) pa.strings pa.pos pa.row
    exact ⟨u,pu,mu.symm ▸ da⟩
  rw [ite_eq_right hit] at pa ⊢
  obtain ⟨u,pu,du⟩ := namedExtra pa.toAt h.row.small h.header.small h.header.tag
    (maskEq.trans saved) pa.row pa.strings pa.name
  exact ⟨u,pu,da.trans du⟩

end Fields
end JobChannel.HTTPS.Agent.ServiceElf.Decode
