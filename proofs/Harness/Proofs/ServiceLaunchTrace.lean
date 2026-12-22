import Harness.Proofs.ServiceLaunchFrame
import Harness.Proofs.ProcessTransportCursorWalk
import Harness.Proofs.Broker.Context

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Launch.Machine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

def consumeCode : Region := ⟨0x18e5,[
  0x48,0x89,0xfa,0x8a,0x0e,0x31,0xc0,0x80,0xf9,0x01,0x0f,0x94,0xc0,0xb9,0x01,0x00,
  0x00,0x00,0x31,0xff,0x80,0x3c,0x0e,0x00,0x0f,0x45,0xc7,0x48,0xff,0xc1,0x48,0x81,
  0xf9,0x20,0x04,0x00,0x00,0x75,0xed,0x31,0xff,0x31,0xc9,0x44,0x8a,0x84,0x3e,0x20,
  0x04,0x00,0x00,0x44,0x88,0x04,0x3a,0x44,0x08,0xc1,0x48,0xff,0xc7,0x48,0x83,0xff,
  0x06,0x75,0xe8,0xbf,0x26,0x04,0x00,0x00,0x45,0x31,0xc0,0x80,0x3c,0x3e,0x00,0x41,
  0x0f,0x45,0xc0,0x48,0xff,0xc7,0x48,0x81,0xff,0x00,0x10,0x00,0x00,0x75,0xec,0x31,
  0xff,0xc6,0x04,0x3e,0x00,0x48,0xff,0xc7,0x48,0x81,0xff,0x00,0x10,0x00,0x00,0x75,
  0xf0,0x85,0xc0,0x0f,0x84,0xaa,0x00,0x00,0x00,0x84,0xc9,0x0f,0x84,0xa2,0x00,0x00,
  0x00,0xf6,0x02,0x01,0x0f,0x85,0x99,0x00,0x00,0x00,0x48,0x8d,0x7a,0x0c,0x31,0xc0,
  0xc6,0x04,0x07,0x00,0x48,0xff,0xc0,0x48,0x3d,0x00,0x04,0x00,0x00,0x75,0xf1,0x55,
  0x48,0x89,0xe5,0xb8,0x24,0x00,0x00,0x00,0x0f,0x05,0x48,0x8d,0x88,0xff,0xfb,0xff,
  0xff,0x48,0x81,0xf9,0x00,0xfc,0xff,0xff,0x5d,0x72,0x68,0x48,0x8d,0x48,0xff,0x45,
  0x31,0xc9,0x48,0xbe,0x03,0x00,0x00,0x00,0x00,0x00,0x04,0x00,0x31,0xff,0x4d,0x89,
  0xc8,0x46,0x8a,0x4c,0x02,0x0c,0x45,0x8d,0x51,0xd0,0x41,0x80,0xfa,0x0a,0x72,0x25,
  0x45,0x89,0xca,0x41,0x80,0xe2,0xdf,0x41,0x80,0xc2,0xbf,0x41,0x80,0xfa,0x1a,0x72,
  0x14,0x45,0x0f,0xb6,0xc9,0x41,0x83,0xc1,0xd3,0x41,0x83,0xf9,0x32,0x77,0x10,0x4c,
  0x0f,0xa3,0xce,0x73,0x0a,0x49,0xff,0xc0,0x4c,0x39,0xc0,0x75,0xc4,0xeb,0x0e,0x4d,
  0x8d,0x48,0x01,0x40,0xb7,0x01,0x4c,0x39,0xc1,0x75,0xb3,0xeb,0x06,0x40,0xf6,0xc7,
  0x01,0x74,0x15,0x31,0xc0,0x31,0xc9,0xc6,0x04,0x0a,0x00,0x48,0xff,0xc1,0x48,0x81,
  0xf9,0x0c,0x04,0x00,0x00,0x75,0xf0,0xc3,0x89,0x42,0x08,0xb8,0x01,0x00,0x00,0x00,
  0xc3]⟩

omit [Bindings] in
theorem consumePin : consumeCode.found ServiceElf.image := sectionAt (by decide +kernel)

open JobChannel.HTTPS.Agent.ServiceElf.Transport (CertStep SafeEdge SiteAt)
open ToolsArgs (certifyAt)

variable {i j n : Nat} {vs : List Word}

/-- Keep the instruction and its store footprint together through all startup loops. -/
inductive Footprint (s t : X86.State σ) : Prop where
  | still : t.external = s.external → Footprint s t
  | above [DataModel σ] {lo hi : Nat} : Binary.Change s t lo hi → 0x100160390 ≤ lo → Footprint s t

inductive StartupPath : X86.State σ → X86.State σ → Prop where
  | nil (s : X86.State σ) : StartupPath s s
  | cons {s t u : X86.State σ} : Member consumeCode s → CertStep s t → Footprint s t →
      StartupPath t u → StartupPath s u

theorem StartupPath.join (l : StartupPath s t) (r : StartupPath t u) : StartupPath s u := by
  induction l with
  | nil => exact r
  | cons m st f _ ih => exact .cons m st f (ih r)

theorem StartupPath.localSteps (p : StartupPath s t) : LocalPath consumeCode s t := by
  induction p with
  | nil => exact .nil _
  | cons m st _ _ ih => exact .cons m st.next ih

structure StartupCursor (a s : X86.State σ) (i : Nat) : Prop extends Binary.Site consumeCode s i where
  route : StartupPath a s
  mem : s.external = a.external

theorem beginCursor (h : Binary.Site consumeCode s i) : StartupCursor s s i :=
  ⟨h,.nil _,rfl⟩

theorem Frame.advance [DataModel σ] (p : Frame s i n vs)
    (h : StartupCursor s t j) (sp : stackPtr t = stackPtr s) : Frame t j n vs :=
  p.readOnly (c := consumeCode) ⟨h.toSite,h.route.localSteps,h.mem⟩ sp

variable {bs : Bytes} {op : X86.State σ → Effect} {pre : X86.State σ → Prop}

theorem recordStep (h : Binary.Site consumeCode s i)
    (run : StepEffect pre (codeRange (pcAt i) bs) op)
    (exactly : StepExact pre (codeRange (pcAt i) bs) op)
    (ok : pre s) (step : stepTo s t) (dest : t.RIP = pcAt j)
    (base : pcAt consumeCode.base + BitVec.ofNat 64 (i-consumeCode.base) = pcAt i := by rfl)
    (bytes : (consumeCode.bytes.drop (i-consumeCode.base)).take bs.length = bs := by rfl)
    (pin : Slice ServiceElf.image i bs := by exact ServiceElf.sectionAt (by decide +kernel))
    (low : i < 0x4c6e := by decide)
    (safe : SafeEdge i (pcAt j) := by decide)
    (site : SiteAt i bs.length s pre := by transport_site) : CertStep s t :=
  ⟨step,h.ready,certifyAt i bs run exactly,h.rip,pin,ok,h.part _ base bytes,low,site,
    by rw [dest]; exact safe⟩

theorem advanceCursor (h : StartupCursor origin s i) (j : Nat)
    (run : StepEffect pre (codeRange (pcAt i) bs) op)
    (exactly : StepExact pre (codeRange (pcAt i) bs) op)
    (ok : pre s)
    (base : pcAt consumeCode.base + BitVec.ofNat 64 (i-consumeCode.base) = pcAt i)
    (bytes : (consumeCode.bytes.drop (i-consumeCode.base)).take bs.length = bs)
    (mem : (applyWrites s (op s).writes).external = s.external)
    (dest : (op s).rip = pcAt j)
    (range : (pcAt consumeCode.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt consumeCode.base).toNat + consumeCode.bytes.length := by decide)
    (pin : Slice ServiceElf.image i bs := by exact ServiceElf.sectionAt (by decide +kernel))
    (low : i < 0x4c6e := by decide)
    (safe : SafeEdge i (pcAt j) := by first | decide | split <;> decide)
    (site : SiteAt i bs.length s pre := by transport_site) :
    ∃ t, StartupCursor origin t j ∧ (op s).Holds s t := by
  have code := h.toSite.part _ base bytes
  obtain ⟨t,step,r,e⟩ := run s h.ready code ok
  have eq := (exactly s h.ready code ok t step).trans mem
  have cert := recordStep h.toSite run exactly ok step (e.rip.trans dest) base bytes pin low safe site
  refine ⟨t,⟨⟨r,e.rip.trans dest,h.wide,CodeIn.of_external_eq eq h.text⟩,
    h.route.join (.cons (by rw [Member,h.rip]; exact range) cert (.still eq) (.nil _)),
    eq.trans h.mem⟩,e⟩

variable [DataModel σ] {x : Word} {a : X86.State σ} {v : BitVec 8}

structure CheckedByte (s t : X86.State σ) (j : Nat) (x : Word) (v : BitVec 8) : Prop
    extends PutByte s t j x v where
  checked : CertStep s t

theorem checkedWrite (h : Binary.Site consumeCode s i) (j : Nat)
    (w : DataWritable s x 1) (v : BitVec 8)
    (run : StepEffect pre (codeRange (pcAt i) bs) op)
    (check : StepExact pre (codeRange (pcAt i) bs) op)
    (ok : pre s)
    (base : pcAt consumeCode.base + BitVec.ofNat 64 (i-consumeCode.base) = pcAt i)
    (bytes : (consumeCode.bytes.drop (i-consumeCode.base)).take bs.length = bs)
    (mem : (applyWrites s (op s).writes).external = memStore s.external x v)
    (dest : (op s).rip = pcAt j)
    (keep : ∀ t, (op s).Holds s t → ∀ r, gpr t r = gpr s r)
    (pin : Slice ServiceElf.image i bs := by exact ServiceElf.sectionAt (by decide +kernel))
    (low : i < 0x4c6e := by decide)
    (safe : SafeEdge i (pcAt j) := by decide)
    (site : SiteAt i bs.length s pre := by transport_site) :
    ∃ t, CheckedByte s t j x v := by
  obtain ⟨t,out⟩ := put h j w v run check ok base bytes mem dest keep
  exact ⟨t,out,recordStep h run check ok out.next out.rip base bytes pin low safe site⟩

structure StartupByte (s t : X86.State σ) (addr : Word) (v : UInt8) : Prop where
  path : StartupPath s t
  ch : Binary.Change s t addr.toNat (addr.toNat+1)
  value : PhysicalMemory.read t.external addr = some v

theorem writtenByte [Separate σ] {p : UInt8} (h : StartupCursor origin s i)
    (w : CheckedByte s a j x v) (tail : StartupCursor a t n)
    (eq : UInt8.ofBitVec v = p) (low : 0x100160390 ≤ x.toNat)
    (range : (pcAt consumeCode.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt consumeCode.base).toNat + consumeCode.bytes.length := by decide) :
    StartupByte origin t x p :=
  ⟨h.route.join (.cons (by rw [Member,h.rip]; exact range) w.checked
    (.above w.toPutByte.change low) tail.route),
    ((Binary.Change.still h.mem).then w.toPutByte.change).then (.still tail.mem),
    by rw [tail.mem,w.toPutByte.read,eq]⟩

end JobChannel.HTTPS.Agent.ServiceElf.Launch.Machine
