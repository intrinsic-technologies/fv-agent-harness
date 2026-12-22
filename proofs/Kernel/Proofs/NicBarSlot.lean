import Kernel.Proofs.NicBarRaw
import Kernel.Proofs.SlotModelReuse
import Kernel.Proofs.SlotModelData
import Kernel.Proofs.SlotUc
import Kernel.Proofs.ScheduleRunSwitch

namespace Kernel.Proofs.Direct
open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware Schedule.SlotMem SlotModel.LeafMem
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

namespace SlotModel.NicBar
structure Access (root : Addr) (m : Ram) (a : Addr) : Prop where
  mapped : ∀ inst : Bindings, SlotUc.Mapping inst m root
  mem : Direct.NicBar.Backed m
  word : Direct.NicBar.Word a

theorem Access.write [inst : Bindings] (s : BusCpu) (ready : Schedule.SlotCore inst s)
    {seg : Segment} {a lin : Addr} (hs : SegAccess seg a lin) (v : BitVec 32)
    (hw : Access s.CR3 s.external.ram lin) :
    (Logical_Mem_Write (size := 32) seg a v .Normal_Alignment false false
      .Memory_Type_Unknown false).run s =
      (.ok (), (Operand.mem lin : Operand 32).write (dataAccess s "store") v) :=
  SlotUc.Mapping.write (s := s) (n := 32) (hw.mapped inst) ⟨.inl ⟨hw.word.lo,hw.word.hi⟩,hw.word.fit⟩
    ready.machine ready.cs ready.priv ⟨ready.debug⟩ hs (.inr (.inr (.inl rfl))) v
    (hw.mem.word hw.word.lo hw.word.hi) .Normal_Alignment (AlignmentOk.normal _ _)

end SlotModel.NicBar

slot_rule NicBar.registerForm
slot_rule IRQ.Library.Kernel.Proofs.Direct.NicBar.registerStep

namespace NicBar

def SlotSite (pc next : Addr) (r : BitVec 5) (off : Nat) (src : BitVec 3) : Prop :=
  ∃ am : AddrMode, am.Valid ∧ am.rexX = 0 ∧ am.rexB = 0 ∧
    Encoded pc (0x89 :: am.modrm src :: am.tail) ∧
    pc + BitVec.ofNat 64 (2 + am.tail.length) = next ∧
    Word (ptr off) ∧ ∀ x : View, x.reg r = ptr off → x.ea am (2 + am.tail.length) = ptr off

theorem slot20959b : SlotSite 0x20959b 0x20959d 1 0x1040 0 := by
  refine ⟨.base 1 .none,by unfold AddrMode.Valid; decide,rfl,rfl,by decide +kernel,
    by decide,by constructor <;> decide,?_⟩
  intro x h
  exact (congrArg (fun a : Addr => a + 0) h).trans (BitVec.add_zero _)

theorem slot20988d : SlotSite 0x20988d 0x20988f 2 0x1044 1 := by
  refine ⟨.base 2 .none,by unfold AddrMode.Valid; decide,rfl,rfl,by decide +kernel,
    by decide,by constructor <;> decide,?_⟩
  intro x h
  exact (congrArg (fun a : Addr => a + 0) h).trans (BitVec.add_zero _)

theorem slot209e14 : SlotSite 0x209e14 0x209e16 1 0x2c 0 := by
  refine ⟨.base 1 .none,by unfold AddrMode.Valid; decide,rfl,rfl,by decide +kernel,
    by decide,by constructor <;> decide,?_⟩
  intro x h
  exact (congrArg (fun a : Addr => a + 0) h).trans (BitVec.add_zero _)

structure Tables (m : Ram) (root : Addr) : Prop where
  slots : UcWalk.Slots m
  path : (root = 0x1a00000 ∧ BootPT.Ready m) ∨
    ∃ i : Fin 16, root = c6iMetalLayout.slotPml4 i ∧ SlotUc.Branch m i

theorem Tables.mapping {m : Ram} {root : Addr} (h : Tables m root) (inst : Bindings) :
    SlotUc.Mapping inst m root := by
  letI := inst
  rcases h.path with ⟨rfl,boot⟩ | ⟨i,rfl,branch⟩
  · exact fun {_} ht => SlotUc.Mapping.boot (inst := inst) boot h.slots ht
  · exact fun {_} ht => branch.mapping (inst := inst) h.slots ht

theorem Tables.frame {m n : Ram} {root : Addr} (h : Tables m root)
    (fr : Frame BootPT.area m n) : Tables n root := by
  refine ⟨h.slots.frame fr,?_⟩
  rcases h.path with ⟨eq,boot⟩ | ⟨i,eq,branch⟩
  · exact .inl ⟨eq,boot.frame fr⟩
  · exact .inr ⟨i,eq,branch.frame_area fr⟩

variable {pc next : Addr} {r : BitVec 5} {off : Nat} {src : BitVec 3} {s : BusCpu}

theorem SlotSite.text (site : SlotSite pc next r off src) : inText pc := by
  obtain ⟨_,_,_,_,enc,_⟩ := site
  exact enc.1

theorem SlotSite.word (site : SlotSite pc next r off src) : Word (ptr off) := by
  obtain ⟨_,_,_,_,_,_,word,_⟩ := site
  exact word

theorem SlotSite.raw [Bindings] (site : SlotSite pc next r off src) (cpu : Schedule.Input s)
    (map : ∀ inst : Bindings, SlotUc.Mapping inst s.external.ram s.CR3) (mem : Backed s.external.ram)
    (ip : s.RIP = pc) (base : (project s).reg r = ptr off) :
    ∃ t : BusCpu, X86.Machine.step s = some (.next t) ∧
      residue t = record (next.toNat - pc.toNat) .store (fun _ => false) (eraseBus s) ∧
      Realizes s t (effect next off (.reg src) (project s)) := by
  obtain ⟨am,hv,hx,hb,enc,inc,word,ea⟩ := site
  let k := 2 + am.tail.length
  have bound : pc.toNat + k ≤ 0x20bd97 := by
    have h := enc.2.1
    simp only [List.length_cons] at h
    unfold k
    omega
  have len : next.toNat - pc.toNat = k := by
    rw [← inc,addr_sum _ _ (by unfold k at bound; omega)]
    omega
  have bytes : Encoded s.RIP (0x89 :: am.modrm src :: am.tail) := ip.symm ▸ enc
  have low : s.RIP.toNat + k ≤ memoryLimit Uart.Bus := by
    rw [ip,bus_limit]
    omega
  have ctx : AddrContext (scanContext s.DS (PrefixSegments.ofState s) []) am :=
    AddrContext.legacy s.DS am hx hb
  have addr : am.addrAt s k = ptr off := (effective s am k).trans (ea _ base)
  have acc : SlotModel.NicBar.Access s.CR3 s.external.ram
      (segAddr (scanContext s.DS (PrefixSegments.ofState s) []) (am.addrAt s k)) := by
    rw [segAddr_of_not ctx.seg,addr]
    exact ⟨map,mem,word⟩
  have step := SlotModel.IRQ.Library.Kernel.Proofs.Direct.NicBar.registerStep s cpu.armed []
    (by simp) (by decide) rfl rfl rfl rfl src am hv ctx.toSeg (bytes.fetch cpu.code) low acc
  simp only [segAddr_of_not ctx.seg] at step
  rw [len]
  refine ⟨_,step,rfl,rfl,?_,rfl,rfl,?_,.memory "store"⟩
  · exact (advancePC cpu.armed.ready _).trans
      ((congrArg (fun a : Addr => a + BitVec.ofNat 64 k) ip).trans inc)
  · rw [afterStep_store_external]
    change memStore s.external (am.addrAt s k) (Source.value (.reg src) (project s)) = _
    rw [addr]
    rfl

theorem SlotSite.bus {t : BusCpu} (site : SlotSite pc next r off src)
    (h : Realizes s t (effect next off (.reg src) (project s))) :
    t.external = {s.external with
      ram := store s.external.ram off ((Source.reg src).value (project s))
      storesRev := (BusMemory.entries (ptr off) ((Source.reg src).value (project s))).reverse ++
        s.external.storesRev} :=
  h.bus.trans (UcWalk.bar_store _ (ptr off) ((Source.reg src).value (project s)) site.word.hi)

end NicBar
end Kernel.Proofs.Direct
