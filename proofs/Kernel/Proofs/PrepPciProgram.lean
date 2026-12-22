import Kernel.Proofs.PrepPciProgramIO
import Kernel.Proofs.PortCodecBarLoops

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepPci
open X86.Machine X86Proofs Kernel.Spec.World Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {g : Setup} {x : View} {a : UInt32} {before after : List UInt32}
variable {loopPC endPC addrPC dataPC saved : Addr}

theorem program_step (addrCall : CallCode addrPC 0x2074d5) (dataCall : CallCode dataPC 0x2074d5)
    (head : ∀ {x : View} {i : Nat}, x.pc = loopPC → x.regs[14] = bump (i*4) → i < 6 →
      Immutable x.ram → PrepCert.Cert g.w g.l 3 x (PortCodec.BarHead addrPC i (after.getD i 0) x))
    (data : ∀ {x : View} {i : Nat}, x.pc = addrPC+5 →
      x.regs[3] = (after.getD i 0).toBitVec.setWidth 64 →
      PrepCert.Cert g.w g.l 2 x (PortCodec.BarData dataPC x))
    (tail : ∀ {x : View} {i : Nat}, x.pc = dataPC+5 → x.regs[14] = bump (i*4) → i < 6 →
      PrepCert.Cert g.w g.l 3 x (PortCodec.BarTail loopPC endPC i x))
    (write : ∀ {i : Nat}, i < 6 → transaction g.h (barState i (updating before after i)) []
      [⟨0xcfc,4,after.getD i 0⟩] = some (barState i (updating before after (i+1)))) :
    WritesBar g loopPC endPC (AtProgram saved) before after := by
  intro i x a hi ip sp back inv
  refine Block.withCode fun code => ?_
  refine Block.cert (head ip inv.1 hi code) ?_
  intro y loaded
  have stack : y.sp = 0x123fec0 := (loaded.keep 4 (by decide) (by decide)).trans sp
  have state : AtProgram saved i y :=
    ⟨(loaded.keep 14 (by decide) (by decide)).trans inv.1,
     (loaded.keep 15 (by decide) (by decide)).trans inv.2⟩
  have low : Low y.ram := by rw [loaded.ram]; exact back
  refine Block.bind (program_calls (a := a) (g := g) addrCall dataCall hi loaded.pc stack low
    loaded.di loaded.si loaded.bx state ?_ (write hi)) ?_
  · intro z pc bx
    exact (data (i := i) pc bx).weaken fun _ ready =>
      ⟨ready.pc,ready.di,ready.si.trans bx,ready.keep 4 (by decide) (by decide),
        ready.keep 14 (by decide) (by decide),ready.keep 15 (by decide) (by decide),ready.ram⟩
  rintro t p ⟨pc,st,idx,kept,rfl⟩
  refine Block.cert (tail pc idx.1 hi) ?_
  intro u next
  exact Block.done ⟨next.pc,(next.keep 4 (by decide) (by decide)).trans st,
    ⟨next.idx,(next.keep 15 (by decide) (by decide)).trans idx.2⟩,
    by rw [next.ram,← loaded.ram]; exact kept,rfl⟩

theorem reset_run (ip : x.pc = 0x20b4e7) (sp : x.sp = 0x123fec0) (back : Low x.ram) :
    Block g x {latch := a,bars := g.h.barMasks}
      (Wrote 0x20b518 (AtProgram x.regs[15]) x.ram resetBars) := by
  refine program_start ip20b4e7 ip (by unfold inText; decide) sp back ?_ g.contract rfl
  exact program_step call20b4fd call20b509 PortCodec.resetHead PortCodec.resetData
    PortCodec.resetTail (reset g.contract)

theorem place_run (ip : x.pc = 0x20b58b) (sp : x.sp = 0x123fec0) (back : Low x.ram)
    (matched : g.h.barMasks = masks) :
    Block g x (query a) (Wrote 0x20b5bc (AtProgram x.regs[15]) x.ram placed) := by
  refine program_start (bars := resetBars) (a := a) ip20b58b ip (by unfold inText; decide) sp back ?_ rfl rfl
  exact program_step call20b5a1 call20b5ad PortCodec.placeHead PortCodec.placeData
    PortCodec.placeTail (place matched)

end Kernel.Proofs.Direct.PrepPci
