import Harness.Proofs.ServiceDecodeRememberCount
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

variable [Separate σ] [StackModel σ]

theorem checkId (p : CheckingId s t 0x461f i)
    (h : Seen s.external seen) (str : StringRow s.external i bs) :
    (if bs ≠ [] ∧ bs.length ≤ 1048576 ∧ seen.length < 137 ∧ bs ∉ seen then
      ∃ u, RememberDone s u seen (seen ++ [bs]) 1
     else ∃ u, RememberDone s u seen seen 0) := by
  have ea : gpr t 12 + (gpr t 15 <<< (2 : Nat)) + 12 = cell i 12 := by rw [p.base,p.idx]; rfl
  obtain ⟨l,hl,field,text⟩ := (p.string str).source
  obtain ⟨a,ha,ga⟩ := x461f (p.site rememberFound).start (p.loaded.read (ea.symm ▸ cell_area str.small (by decide)))
  rw [ea,show memLoad _ _ 32 = _ from field,u32_widen (by omega)] at ga
  obtain ⟨b,hb,gb⟩ := x4624 ha
  have addr : gpr b 7 + gpr b 0 = bump decoded l := by rw [BitVec.add_comm,gb,ga]; rfl
  have loc : gpr b 7 + (gpr b 0 <<< (0 : Nat)) + 0 = bump decoded l := by
    rw [BitVec.shiftLeft_zero,show (0 : Word) = 0#64 from rfl,BitVec.add_zero,addr]
  have pb := p.later hb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
    (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  have := text.lo
  have := text.hi
  obtain ⟨c,hc,gc,fc⟩ := x462b (pb.site rememberFound).start
    (by rw [loc]; exact pb.loaded.read (.inr (.inr (.inl (by omega)))))
  obtain ⟨d,hd,gd⟩ := x462f hc
  rw [fc,loc,hb.mem] at hd
  by_cases empty : bs = []
  · rw [ite_eq_right (fun h => h.1 empty)]
    rw [text.first.mpr empty,beq_self_eq_true] at hd
    exact rememberSame (pb.toCallee.later hd (by rw [gd,gc]) (by rw [gd,gc])) h
      (by rw [dword,gd,gc]; exact pb.zero) (by decide)
  rw [beq_eq_false_iff_ne.mpr (fun hz => empty (text.first.mp hz))] at hd
  obtain ⟨e,he,ge⟩ := x4635 hd
  have src : gpr d 7 + gpr d 0 = bump decoded l := by rw [gd,gc,addr]
  rw [src] at ge
  have pe := pb.later he (by rw [ge,gd,gc]; rfl) (by rw [ge,gd,gc]; rfl)
    (by rw [ge,gd,gc]; rfl) (by rw [ge,gd,gc]; rfl) (by rw [ge,gd,gc]; rfl) (by rw [ge,gd,gc]; rfl)
  obtain ⟨f,w⟩ := x4638 (pe.site rememberFound) pe.pushRoom
  obtain ⟨g,pg,_,len,keep⟩ := pe.toCallee.strlen (bs := bs) w
    (Nat.lt_of_lt_of_le (by decide) p.wide) (by rw [he.mem,hb.mem,ge]; exact text)
  have after : CheckingId s g 0x463d i :=
    ⟨pg,by rw [dword,keep 3 (by decide)]; exact pe.value,
      by rw [dword,keep 14 (by decide)]; exact pe.zero,
      (keep 12 (by decide)).trans pe.base,(keep 15 (by decide)).trans pe.idx⟩
  obtain ⟨r,hr,gr,fr⟩ := x463d (pg.site rememberFound).start
  obtain ⟨u,hu,gu⟩ := x4643 hr
  rw [fr,len,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := str.bound; omega),
    show (0x100000 : Word).toNat = 1048576 from rfl] at hu
  have pu := after.later hu (by rw [gu,gr]) (by rw [gu,gr]) (by rw [gu,gr])
    (by rw [gu,gr]) (by rw [gu,gr]) (by rw [gu,gr])
  by_cases fit : bs.length ≤ 1048576
  · rw [decide_eq_true fit] at pu
    simpa only [ne_eq,empty,not_false_eq_true,fit,true_and] using rememberScan pu h str
  · rw [decide_eq_false fit] at pu
    rw [ite_eq_right (fun h => fit h.2.1)]
    exact rememberSame pu.toCallee h pu.zero (by decide)

theorem rememberKind (p : CheckingId s t 0x4614 i)
    (h : Seen s.external seen) (small : i ≤ 65536) (str : MaybeString s.external i opt) :
    (match opt with
     | none => ∃ u, RememberDone s u seen seen 0
     | some bs =>
       if bs ≠ [] ∧ bs.length ≤ 1048576 ∧ seen.length < 137 ∧ bs ∉ seen then
         ∃ u, RememberDone s u seen (seen ++ [bs]) 1
       else ∃ u, RememberDone s u seen seen 0) := by
  have ea : gpr t 12 + (gpr t 15 <<< (2 : Nat)) + 0 = cell i 0 := by rw [p.base,p.idx]; rfl
  obtain ⟨a,ha,ga,fa⟩ := x4614 (p.site rememberFound).start (p.loaded.read (ea.symm ▸ cell_area small (by decide)))
  obtain ⟨b,hb,gb⟩ := x4619 ha
  have := cell_nat small (k := 0) (by decide)
  have := p.args.room.1
  have same := p.total.load (cell i 0) 32 (by omega) (by simp only [Spills,Nowhere,or_false]; intros; omega)
  rw [fa,ea,same] at hb
  have pb := p.later hb (by rw [gb,ga]) (by rw [gb,ga]) (by rw [gb,ga])
    (by rw [gb,ga]) (by rw [gb,ga]) (by rw [gb,ga])
  cases str with
  | other ne =>
    rw [beq_eq_false_iff_ne.mpr ne] at pb
    exact rememberSame pb.toCallee h pb.zero (by decide)
  | string kind text =>
    rw [show memLoad _ _ 32 = 3 from kind,beq_self_eq_true] at pb
    exact checkId pb h text

end JobChannel.HTTPS.Agent.ServiceElf.Decode
