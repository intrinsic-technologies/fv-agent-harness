import Harness.Proofs.Controller.ParseHeader
import Harness.Proofs.Controller.ParseRun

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

namespace Parsing
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {cnt size calls idx seen off : Nat}
  {ch tag : UInt8} {name body rest : Bytes} {keys olds : List Bytes}
  {item : Harness.Item} {batch todo : List Harness.Item} {call : Harness.Call}

variable [StackModel σ] [Separate σ]

theorem prologue (p : FrameAt img s 0x4da 32 [pcAt 0x1c6]) (f : parseCode.found img)
    (sp : stackPtr s = entrySP) :
    ∃ t, FrameAt img t 0x4e7 26 (saved s) ∧ CheckedRun s t ∧
      Binary.Change s t savedSP.toNat entrySP.toNat ∧ stackPtr t = savedSP ∧
      gpr t 5 = basePtr ∧ gpr t 7 = gpr s 7 ∧ gpr t 9 = gpr s 9 := by
  obtain ⟨a,pa,wa⟩ := save4da f p
  have spa : stackPtr a = basePtr := by rw [wa.sp,pushAddr,sp]; rfl
  have cha := (down p wa).2
  rw [spa,sp] at cha
  obtain ⟨b,cb,eb⟩ := at4db (Compiled.start (pa.site f))
  have sb : stackPtr b = stackPtr a := by change gpr b 4 = _; rw [eb]; rfl
  have spb := sb.trans spa
  have pb := pa.move cb sb
  have fp : gpr b 5 = basePtr := by rw [eb]; exact spa
  obtain ⟨c,pc,wc⟩ := save4de f pb
  have spc : stackPtr c = driveSP-24 := by rw [wc.sp,pushAddr,spb]; rfl
  have chc := (down pb wc).2
  rw [spc,spb] at chc
  obtain ⟨d,pd,wd⟩ := save4e0 f pc
  have spd : stackPtr d = driveSP-32 := by rw [wd.sp,pushAddr,spc]; rfl
  have chd := (down pc wd).2
  rw [spd,spc] at chd
  obtain ⟨e,pe,we⟩ := save4e2 f pd
  have spe : stackPtr e = driveSP-40 := by rw [we.sp,pushAddr,spd]; rfl
  have che := (down pd we).2
  rw [spe,spd] at che
  obtain ⟨g,pg,wg⟩ := save4e4 f pe
  have spg : stackPtr g = driveSP-48 := by rw [wg.sp,pushAddr,spe]; rfl
  have chg := (down pe wg).2
  rw [spg,spe] at chg
  obtain ⟨h,ph,wh⟩ := save4e6 f pg
  have sph : stackPtr h = savedSP := by rw [wh.sp,pushAddr,spg]; rfl
  have chh := (down pg wh).2
  rw [sph,spg] at chh
  have change : Binary.Change s h savedSP.toNat entrySP.toNat :=
    (((((((cha.expand (by decide) (by decide)).then
      (.still cb.mem)).then
      (chc.expand (by decide) (by decide))).then
      (chd.expand (by decide) (by decide))).then
      (che.expand (by decide) (by decide))).then
      (chg.expand (by decide) (by decide))).then
      (chh.expand (by decide) (by decide)))
  have route : CheckedRun s h :=
    (((((((CheckedRun.single p.rip wa.checked).join (.parser cb.encoded)).join
      (.single pb.rip wc.checked)).join
      (.single pc.rip wd.checked)).join
      (.single pd.rip we.checked)).join
      (.single pe.rip wg.checked)).join
      (.single pg.rip wh.checked))
  have bank := ph
  rw [show gpr b 15 = gpr s 15 by
      rw [eb]; exact wa.keep 15 (by decide),
    show gpr c 14 = gpr s 14 by
      rw [wc.keep 14 (by decide),eb]; exact wa.keep 14 (by decide),
    show gpr d 13 = gpr s 13 by
      rw [wd.keep 13 (by decide),wc.keep 13 (by decide),eb]; exact wa.keep 13 (by decide),
    show gpr e 12 = gpr s 12 by
      rw [we.keep 12 (by decide),wd.keep 12 (by decide),wc.keep 12 (by decide),eb]; exact wa.keep 12 (by decide),
    show gpr g 3 = gpr s 3 by
      rw [wg.keep 3 (by decide),we.keep 3 (by decide),wd.keep 3 (by decide),wc.keep 3 (by decide),eb]; exact wa.keep 3 (by decide)] at bank
  exact ⟨h,bank,route,change,sph,by rw [wh.keep 5 (by decide),wg.keep 5 (by decide),we.keep 5 (by decide),wd.keep 5 (by decide),wc.keep 5 (by decide),fp],
    by rw [wh.keep 7 (by decide),wg.keep 7 (by decide),we.keep 7 (by decide),wd.keep 7 (by decide),wc.keep 7 (by decide),eb]; exact wa.keep 7 (by decide),
    by rw [wh.keep 9 (by decide),wg.keep 9 (by decide),we.keep 9 (by decide),wd.keep 9 (by decide),wc.keep 9 (by decide),eb]; exact wa.keep 9 (by decide)⟩

end Parsing

end JobChannel.Controller
