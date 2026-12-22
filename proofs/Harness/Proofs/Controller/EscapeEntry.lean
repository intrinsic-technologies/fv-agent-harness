import Harness.Proofs.Controller.DriveSaved
import Harness.Proofs.Controller.EscapeStack
import Harness.Proofs.Controller.EscapeOpenSites

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

namespace Writing
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v sp fp : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ed : Edition} {level off len count tag slot : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}

variable [StackModel σ] [Separate σ]

theorem enterEscape (p : FrameAt img s 0xb80 7 [pcAt j])
    (f : (escapeCode ed).found img) (space : Storage s)
    (sp : stackPtr s = escapeSP+56) :
    ∃ t, Opened img s t 0xb8e j escapeSP := by
  obtain ⟨a,pa,wa⟩ := saveb80 f p
  have spa : stackPtr a = escapeSP+48 := by rw [wa.sp,pushAddr,sp]; rfl
  have cha := (down p wa).2
  rw [spa,sp] at cha
  obtain ⟨b,cb,eb⟩ := atb81 (Compiled.start (pa.site f))
  have sb : stackPtr b = stackPtr a := by change gpr b 4 = _; rw [eb]; rfl
  have spb := sb.trans spa
  have pb := pa.move cb sb
  have fp : gpr b 5 = escapeSP+48 := by rw [eb]; exact spa
  obtain ⟨c,pc,wc⟩ := saveb84 f pb
  have spc : stackPtr c = escapeSP+40 := by rw [wc.sp,pushAddr,spb]; rfl
  have chc := (down pb wc).2
  rw [spc,spb] at chc
  obtain ⟨d,pd,wd⟩ := saveb86 f pc
  have spd : stackPtr d = escapeSP+32 := by rw [wd.sp,pushAddr,spc]; rfl
  have chd := (down pc wd).2
  rw [spd,spc] at chd
  obtain ⟨e,pe,we⟩ := saveb88 f pd
  have spe : stackPtr e = escapeSP+24 := by rw [we.sp,pushAddr,spd]; rfl
  have che := (down pd we).2
  rw [spe,spd] at che
  obtain ⟨g,pg,wg⟩ := saveb8a f pe
  have spg : stackPtr g = escapeSP+16 := by rw [wg.sp,pushAddr,spe]; rfl
  have chg := (down pe wg).2
  rw [spg,spe] at chg
  obtain ⟨h,ph,wh⟩ := saveb8c f pg
  have sph : stackPtr h = escapeSP+8 := by rw [wh.sp,pushAddr,spg]; rfl
  have chh := (down pg wh).2
  rw [sph,spg] at chh
  obtain ⟨t,pt,wt⟩ := saveb8d f ph
  have spt : stackPtr t = escapeSP := by rw [wt.sp,pushAddr,sph]; rfl
  have cht := (down ph wt).2
  rw [spt,sph] at cht
  have change : Binary.Change s t escapeSP.toNat (stackPtr s).toNat := by
    rw [sp]
    exact ((((((((cha.expand (by decide) (by decide)).then
      (.still cb.mem)).then
      (chc.expand (by decide) (by decide))).then
      (chd.expand (by decide) (by decide))).then
      (che.expand (by decide) (by decide))).then
      (chg.expand (by decide) (by decide))).then
      (chh.expand (by decide) (by decide))).then
      (cht.expand (by decide) (by decide)))
  have route : CheckedTravel s t :=
    ((((((((CheckedTravel.step p.rip wa.checked).join
      (.path cb.encoded)).join
      (.step pb.rip wc.checked)).join
      (.step pc.rip wd.checked)).join
      (.step pd.rip we.checked)).join
      (.step pe.rip wg.checked)).join
      (.step pg.rip wh.checked)).join
      (.step ph.rip wt.checked))
  have bank := pt.bank.used
  rw [spt] at bank
  have saved := bank.2.2
  rw [show gpr b 15 = gpr s 15 by
      rw [eb]; exact wa.keep 15 (by decide),
    show gpr c 14 = gpr s 14 by
      rw [wc.keep 14 (by decide),eb]; exact wa.keep 14 (by decide),
    show gpr d 13 = gpr s 13 by
      rw [wd.keep 13 (by decide),wc.keep 13 (by decide),eb]; exact wa.keep 13 (by decide),
    show gpr e 12 = gpr s 12 by
      rw [we.keep 12 (by decide),wd.keep 12 (by decide),wc.keep 12 (by decide),eb]; exact wa.keep 12 (by decide),
    show gpr g 3 = gpr s 3 by
      rw [wg.keep 3 (by decide),we.keep 3 (by decide),wd.keep 3 (by decide),wc.keep 3 (by decide),
      eb]; exact wa.keep 3 (by decide)] at saved
  refine ⟨t,⟨pt.toPlaced,space.move change,spt⟩,route,change,saved,?_,?_,?_,?_⟩
  · rw [wt.keep 5 (by decide),wh.keep 5 (by decide),wg.keep 5 (by decide),we.keep 5 (by decide),
      wd.keep 5 (by decide),wc.keep 5 (by decide),fp]
  · rw [wt.keep 7 (by decide),wh.keep 7 (by decide),wg.keep 7 (by decide),we.keep 7 (by decide),
      wd.keep 7 (by decide),wc.keep 7 (by decide),eb]; exact wa.keep 7 (by decide)
  · rw [wt.keep 6 (by decide),wh.keep 6 (by decide),wg.keep 6 (by decide),we.keep 6 (by decide),
      wd.keep 6 (by decide),wc.keep 6 (by decide),eb]; exact wa.keep 6 (by decide)
  · rw [wt.keep 2 (by decide),wh.keep 2 (by decide),wg.keep 2 (by decide),we.keep 2 (by decide),
      wd.keep 2 (by decide),wc.keep 2 (by decide),eb]; exact wa.keep 2 (by decide)

end Writing

end JobChannel.Controller
