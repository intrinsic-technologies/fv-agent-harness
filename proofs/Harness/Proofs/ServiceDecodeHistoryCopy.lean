import Harness.Proofs.ServiceDecodeHistorySeparator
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

variable [Separate σ] {l r : Nat}

structure CopyRow (s t : X86.State σ) (bs : Bytes) (a i l n : Nat) : Prop
    extends AtHistory s t 0x406b bs where
  initial : dword t 12 = BitVec.ofNat 32 (a+1)
  base : gpr t 13 = values
  index : gpr t 14 = rowIndex i
  sizeReg : gpr t 15 = BitVec.ofNat 64 n
  dst : gpr t 7 = gpr t 3
  src : gpr t 6 = bump decoded l
  count : gpr t 2 = BitVec.ofNat 64 n

theorem historyOffsets (p : Row s t 0x4048 bs a i) (small : i ≤ 65536)
    (start : field32 s.external (cell i 12) l) (finish : field32 s.external (cell i 16) r)
    (order : l < r) (bound : r ≤ 4194304) :
    ∃ u, CopyRow s u bs a i l (r-l) := by
  obtain ⟨b,hb,gb⟩ := x4048 p.toSite.start
  rw [p.index,u32_widen (by omega)] at gb
  have val : gpr b 0 = BitVec.ofNat 64 i := by rw [gb]; rfl
  obtain ⟨c,hc,gc⟩ := x404a hb
  rw [val,show (0 : Word) = 0#64 from rfl,rowAddress] at gc
  have pc := p.toAtHistory.later hc (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl)
  have addr : gpr c 13 + (gpr c 14 <<< (2 : Nat)) + 0xc = cell i 12 := by
    have base : gpr c 13 = values := by rw [gc,gb]; exact p.base
    rw [base,gc]; rfl
  obtain ⟨d,hd,gd⟩ := x404e pc.toSite.start (pc.loaded.read (addr.symm ▸ cell_area small (by decide)))
  rw [addr,pc.cell small (by decide) start,u32_widen (by omega)] at gd
  have pd := pc.later hd (by rw [gd]; rfl) (by rw [gd]; rfl)
  have ea : gpr d 13 + (gpr d 14 <<< (2 : Nat)) + 0x10 = cell i 16 := by
    have base : gpr d 13 = values := by rw [gd,gc,gb]; exact p.base
    rw [base,gd,gc]; rfl
  obtain ⟨e,he,ge⟩ := x4053 pd.toSite.start (pd.loaded.read (ea.symm ▸ cell_area small (by decide)))
  rw [ea,pd.cell small (by decide) finish,u32_widen (by omega)] at ge
  have left : dword e 6 = BitVec.ofNat 32 l := by rw [dword,ge,gd]; exact u32_narrow
  have right : dword e 15 = BitVec.ofNat 32 r := by rw [dword,ge]; exact u32_narrow
  obtain ⟨f,hf,gf⟩ := x4058 he
  rw [left,right,BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega),u32_widen (by omega)] at gf
  obtain ⟨g,hg,gg⟩ := x405b hf
  have src : gpr g 6 = BitVec.ofNat 64 l := by rw [gg,gf,ge,gd]; rfl
  have val0 : gpr g 0 = decoded := by rw [gg]; rfl
  obtain ⟨h,hh,gh⟩ := x4062 hg
  rw [src,val0,BitVec.add_comm] at gh
  obtain ⟨k,hk,gk⟩ := x4065 hh
  obtain ⟨u,hu,gu⟩ := x4068 hk
  refine ⟨u,pd.later hu (by rw [gu,gk,gh,gg,gf,ge]; rfl) (by rw [gu,gk,gh,gg,gf,ge]; rfl),
    ?_,?_,?_,?_,?_,?_,?_⟩
  · rw [dword,gu,gk,gh,gg,gf,ge,gd,gc,gb]; exact p.initial
  · rw [gu,gk,gh,gg,gf,ge,gd,gc,gb]; exact p.base
  · rw [gu,gk,gh,gg,gf,ge,gd,gc]; rfl
  · rw [gu,gk,gh,gg,gf]; rfl
  · rw [gu,gk]; rfl
  · rw [gu,gk,gh]; rfl
  · rw [gu,gk,gh,gg,gf]; rfl

theorem historyCopy [StackModel σ] (p : CopyRow s t bs a i l xs.length)
    (src : Resident s.external (bump decoded l) xs)
    (bound : l + xs.length ≤ 4194304)
    (fit : bs.length + xs.length ≤ (dword s 1).toNat) :
    ∃ u, AtHistory s u 0x4073 (bs ++ xs) ∧ dword u 12 = BitVec.ofNat 32 (a+1) ∧
      gpr u 13 = values ∧ gpr u 14 = rowIndex i := by
  obtain ⟨b,w⟩ := x406b p.toSite p.pushRoom
  have c := p.toAtHistory.called w
  have dst : gpr b 7 = gpr t 3 := (w.keep 7 (by decide)).trans p.dst
  have off : gpr b 6 = bump decoded l := (w.keep 6 (by decide)).trans p.src
  have size : gpr b 2 = BitVec.ofNat 64 xs.length := (w.keep 2 (by decide)).trans p.count
  have := p.dest
  have := p.args.high
  have := p.args.low
  have := c.room.1
  have base : decoded.toNat = 0x1009e7770 := rfl
  have atSrc : (gpr b 6).toNat = 0x1009e7770 + l := by rw [off,bump_nat _ _ (by omega),base]
  have atDst := congrArg BitVec.toNat dst
  have dest : Dest b xs.length := ⟨.inr (.inr (.inr (.inr (by omega)))),by omega,.inl (by omega)⟩
  have source : Resident (libSpill b) (gpr b 6) xs := by
    rw [off] at atSrc ⊢
    exact c.source p.toAtHistory src (by omega) (by omega)
  have input := copyInput c.room c.loaded dest source (.inr (.inr (.inl (by omega)))) (.inr (by omega))
  have layout := writeLayout c.room c.loaded
    (by rw [c.target]; exact Nat.lt_of_lt_of_le (by decide) p.wide) Ulib.memcpyFound dest
  obtain ⟨d,ret⟩ := Ulib.memcpy_ret ⟨w.ready,w.rip,p.wide,c.loaded.code Ulib.memcpyFound⟩
    layout input size (by omega)
  have ch : Changed t.external d.external (fun k => LocalWrites s 0 k ∨ SpanAt (gpr t 3) xs.length k) := by
    rw [ret.mem,← dst]
    exact (c.delta.widen (fun _ h => .inl h)).trans
      ((prefixChange dest _ (Nat.le_refl _)).widen (fun _ h => .inr h))
  have site : Binary.Site historyCode d 0x4070 :=
    ⟨ret.ready,ret.rip.trans c.target,p.wide,(ch.live p.loaded).code historyFound⟩
  obtain ⟨e,he,ge⟩ := x4070 site.start
  have old : gpr d 3 = gpr t 3 := (ret.saved 3 (by decide)).trans (w.keep 3 (by decide))
  have delta : gpr d 15 = BitVec.ofNat 64 xs.length :=
    (ret.saved 15 (by decide)).trans ((w.keep 15 (by decide)).trans p.sizeReg)
  rw [old,delta] at ge
  refine ⟨e,p.toAtHistory.emit he.toSite (((walk_one w.step).join ret.path.path).join he.path)
    ?_ ?_ (he.mem.symm ▸ ch) ?_ fit,?_,?_,?_⟩
  · change gpr e 4 = _
    rw [ge]; exact ret.sp.trans c.stack
  · rw [ge]; rfl
  · rw [he.mem,ret.mem,← dst]; exact fullBytes c.room c.loaded dest
  · have eq : gpr e 12 = gpr d 12 := by rw [ge]; rfl
    rw [dword,eq,ret.saved 12 (by decide),w.keep 12 (by decide)]; exact p.initial
  · rw [ge]; exact (ret.saved 13 (by decide)).trans ((w.keep 13 (by decide)).trans p.base)
  · rw [ge]; exact (ret.saved 14 (by decide)).trans ((w.keep 14 (by decide)).trans p.index)

end JobChannel.HTTPS.Agent.ServiceElf.Decode
