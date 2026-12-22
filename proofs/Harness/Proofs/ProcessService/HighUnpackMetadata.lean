import Harness.Proofs.ProcessService.HighUnpackTools

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

open scoped JobChannel.HTTPS.Agent.ServiceElf.Transport.DecoderScope

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Fields.Certified
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
open Transport (CertCursor CertWalk CertStep SafeReturn HighStrcmp certMemsetRet)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [translation : Translate_Linear_To_Physical.Semantics σ]
    [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s t u v : X86.State σ} {i j k stop pc n : Nat} {x : Word}
    {bs xs ys : Bytes} {bits : BitVec 32} {ok : Bool} {ks : List Nat}
    {obj : Nat} {f : Index} {vs : List Member}

variable {v : Member}
variable [Separate σ] [StackModel σ]

theorem namedExtra (cmp : HighStrcmp) (p : Position s t 0x44e6) (small : i ≤ 65536) (kind : n < 32)
    (tag : field32 s.external (cell i 0) n)
    (saved : (memLoad t.external (frameAt s 48) 64).setWidth 32 = bits)
    (row : gpr t 3 = cell i 0) (strings : gpr t 14 = decoded)
    (name : CText s.external (gpr t 13) bs) :
    ∃ u, Pass s u bits (extraAllowed bs n) ∧ Changed t.external u.external (nested s) := by
  obtain ⟨a,ha,ga⟩ := x44e6 (CertCursor.start p.site)
  rw [BitVec.xor_self] at ga
  obtain ⟨b,hb,gb⟩ := x44e9 ha
  have pb := p.later hb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  have scan : ExtraScan s b 0x44f0 i 0 bs :=
    ⟨pb,by rw [gb,ga]; exact row,by rw [gb,ga]; exact strings,by rw [gb]; rfl,
      by rw [gb,ga]; rfl,by rw [gb,ga]; exact name⟩
  obtain ⟨c,pc,dc⟩ := extraLoop cmp (fuel := 25) scan (by decide) rfl
  rw [hb.mem] at dc
  let q := search metadata bs 25 0
  have eq : ExtraScan s c (extraPC q) i q bs := pc
  have hq : q ≤ 25 := (searchBound metadata bs 25 0).2
  change ∃ u, Pass s u bits (if q = 25 then false else accepts q n) ∧ _
  unfold extraPC at eq
  by_cases endOfTable : q = 25
  · rw [ite_eq_left endOfTable] at eq ⊢
    obtain ⟨d,hd,gd⟩ := x4511 (CertCursor.start eq.site)
    exact ⟨d,eq.toPosition.later hd (by rw [gd]) (by rw [gd]),hd.mem.symm ▸ dc⟩
  rw [ite_eq_right endOfTable] at eq ⊢
  obtain ⟨u,pu,mu⟩ := testMask (bits := bits) eq (by omega) small kind tag
    (by rw [nestedRead p.args dc (by decide),saved])
  exact ⟨u,pu,mu.symm ▸ dc⟩

theorem checkTools (p : Position s t 0x4552) (h : Matches s.external i j v)
    (saved : (memLoad t.external (frameAt s 48) 64).setWidth 32 = bits)
    (offset : memLoad t.external (frameAt s 64) 64 = rowIndex i)
    (strings : gpr t 14 = decoded) (pos : dword t 15 = BitVec.ofNat 32 i)
    (row : gpr t 3 = cell i 0) :
    ∃ u, Pass s u bits ((v.kind == 2) && v.children.all (· == 1)) ∧ u.external = t.external := by
  have small := h.row.small
  have := h.header.small
  have addr : gpr t 3 + 0 = cell i 0 := by
    rw [row,show (0 : Word) = 0#64 from rfl,BitVec.add_zero]
  obtain ⟨a,ha,ga,fa⟩ := x4552 (CertCursor.start p.site)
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

structure MetaAt (s t : X86.State σ) (pc i : Nat) (bs : Bytes) : Prop extends Position s t pc where
  row : gpr t 3 = cell i 0
  strings : gpr t 14 = decoded
  pos : dword t 15 = BitVec.ofNat 32 i
  name : CText s.external (gpr t 13) bs

theorem compareTools (cmp : HighStrcmp) (p : KeyScan s t 0x44c4 i k) (h : KeyRow s.external i bs)
    (offset : memLoad t.external (frameAt s 64) 64 = rowIndex i)
    (base : gpr t 6 = values) :
    ∃ u, MetaAt s u (if bs = literal "tools" then 0x4552 else 0x44e6) i bs ∧
      Changed t.external u.external (nested s) := by
  obtain ⟨a,ha,ga⟩ := x44c4 (CertCursor.start p.site) (p.localRead 64 (by decide))
  rw [p.frame 64,offset] at ga
  obtain ⟨b,hb,gb⟩ := x44c8 ha
  have loc : gpr a 6 + (gpr a 0 <<< (2 : Nat)) + 0 = cell i 0 := by
    have v : gpr a 6 = values := by rw [ga]; exact base
    rw [v,ga]; rfl
  rw [loc] at gb
  have pb := p.toPosition.later hb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  have addr : gpr b 12 + 0 = cell i 8 := by
    rw [show (0 : Word) = 0#64 from rfl,BitVec.add_zero,gb,ga]; exact p.offset
  obtain ⟨l,hl,off,text⟩ := h.source
  obtain ⟨c,hc,gc⟩ := x44cc (CertCursor.start pb.site)
    (pb.loaded.read (addr.symm ▸ cell_area h.small (by decide)))
  rw [addr,pb.table h.small (by decide),show memLoad _ _ 32 = _ from off,u32_widen (by omega)] at gc
  obtain ⟨d,hd,gd⟩ := x44d0 hc
  have src : gpr c 13 + gpr c 14 = bump decoded l := by
    rw [BitVec.add_comm,gc,gb,ga]; exact congrArg (fun x => x + BitVec.ofNat 64 l) p.strings
  rw [src] at gd
  obtain ⟨e,he,ge⟩ := x44d3 hd
  obtain ⟨f,hf,gf⟩ := x44d6 he
  have pf := pb.later hf (by rw [gf,ge,gd,gc]; rfl) (by rw [gf,ge,gd,gc]; rfl)
  obtain ⟨g,w,call⟩ := x44dd pf.site pf.pushRoom
  obtain ⟨r,pr,delta,eq,keep⟩ := pf.compare cmp w call (by decide) (Nat.lt_of_lt_of_le (by decide) p.wide)
    (xs := bs) (by rw [gf,ge,gd]; exact pf.text text) toolsName (by rw [gf]; rfl)
  rw [hf.mem,hb.mem] at delta
  obtain ⟨y,hy,gy,fy⟩ := x44e2 (CertCursor.start pr.site)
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

theorem checkMetadata (cmp : HighStrcmp) (p : KeyScan s t 0x44c4 i k) (h : Matches s.external i j v)
    (saved : (memLoad t.external (frameAt s 48) 64).setWidth 32 = bits)
    (offset : memLoad t.external (frameAt s 64) 64 = rowIndex i)
    (base : gpr t 6 = values) :
    ∃ u, Pass s u bits v.accepted ∧ Changed t.external u.external (nested s) := by
  obtain ⟨a,pa,da⟩ := compareTools cmp p h.row offset base
  have maskEq := congrArg (BitVec.setWidth 32) (nestedRead p.args da (k := 48) (by decide))
  unfold Member.accepted
  by_cases hit : v.name = literal "tools"
  · rw [ite_eq_left hit] at pa ⊢
    obtain ⟨u,pu,mu⟩ := checkTools pa.toPosition h (maskEq.trans saved)
      ((nestedRead p.args da (by decide)).trans offset) pa.strings pa.pos pa.row
    exact ⟨u,pu,mu.symm ▸ da⟩
  rw [ite_eq_right hit] at pa ⊢
  obtain ⟨u,pu,du⟩ := namedExtra cmp pa.toPosition h.row.small h.header.small h.header.tag
    (maskEq.trans saved) pa.row pa.strings pa.name
  exact ⟨u,pu,da.trans du⟩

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
    obtain ⟨a,ha,ga,fa⟩ := x44b3 (CertCursor.start q.site) rd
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
    have pc := p.toPosition.later hc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
    refine ⟨c,⟨pc,?_,?_,?_,?_,?_⟩,?_,hc.mem⟩
    · rw [dword,gc,gb,ga]; exact p.row
    · rw [gc,gb,ga]; exact p.strings
    · rw [gc,gb,ga]; exact p.offset
    · rw [gc,gb,ga]; exact p.index
    · rw [gc,gb,ga]; exact p.name
    · rw [gc,gb,ga]; rfl
  rw [ite_eq_right noneLeft]
  have q : KeyScan s t 0x4516 i k := by simpa only [keyPC,ite_eq_right noneLeft] using p
  obtain ⟨a,ha,ga,fa⟩ := x4516 (CertCursor.start q.site) rd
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
      have pg := p.toPosition.later hg (by rw [gg,gf,ge,gd,gc,gb,ga]; rfl) (by rw [gg,gf,ge,gd,gc,gb,ga]; rfl)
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
    have pr := p.toPosition.later hr (by rw [gr,gg,gf,ge,gd,gc,gb,ga]; rfl) (by rw [gr,gg,gf,ge,gd,gc,gb,ga]; rfl)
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
  have pe := p.toPosition.later he (by rw [ge,gd,gc,gb,ga]; rfl) (by rw [ge,gd,gc,gb,ga]; rfl)
  refine ⟨e,⟨pe,?_,?_,?_,?_,?_⟩,?_,he.mem⟩
  · rw [dword,ge,gd,gc,gb,ga]; exact p.row
  · rw [ge,gd,gc,gb,ga]; exact p.strings
  · rw [ge,gd,gc,gb,ga]; exact p.offset
  · rw [ge,gd,gc,gb,ga]; exact p.index
  · rw [ge,gd,gc,gb,ga]; exact p.name
  · rw [ge,gd,gc,gb,ga]; rfl

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Fields.Certified
