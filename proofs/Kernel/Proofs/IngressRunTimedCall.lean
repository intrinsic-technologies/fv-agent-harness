import Kernel.Proofs.IngressRunTimedReuse
import Kernel.Proofs.IngressRunEither
import Kernel.Proofs.IngressRunTimedGuard
import Kernel.Proofs.IngressRunTimedReads
import Kernel.Proofs.IngressRunTimedSitesHeader
import Kernel.Proofs.IngressRunTimedSitesLength
import Kernel.Proofs.IngressRunTimedSitesChecksum
import Kernel.Proofs.IngressRunTimedSitesTcp

namespace Kernel.Proofs.Direct.IngressFilter.Timed
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

timed_rule Leaf.bind
timed_rule Leaf.weaken
timed_rule Leaf.atPc
timed_rule clearBad
timed_rule macPart
timed_rule Tests.macWord
timed_rule macFields
timed_rule Header.loadByte
timed_rule WordAt.more
timed_rule Header.loadTwo
timed_rule Header.ipLength
timed_rule WordAt.merge
timed_rule WordAt.immediate
timed_rule WordAt.config
timed_rule Tests.extend
timed_rule Header.etherType
timed_rule Header.version
timed_rule Header.flags
timed_rule Header.protocol
timed_rule Header.provider
timed_rule Header.host
timed_rule Header.port
timed_rule headerFields
timed_rule minLength
timed_rule maxLength
timed_rule clampLength
timed_rule Header.lowOffset
timed_rule highOffset
timed_rule Header.offsets
timed_rule Header.countLength
timed_rule Header.checks
timed_rule throughHeader
timed_rule ipStart
timed_rule ipPair
timed_rule Leaf.jcc
timed_rule ipIncrement
timed_rule ipJump
timed_rule ipNext
timed_rule IpSum.round
timed_rule IpSum.loop
timed_rule ipSum
timed_rule carryStep
timed_rule finishFold
timed_rule ipFold
timed_rule tcpFold
timed_rule seedLength
timed_rule Seed.more
timed_rule seedWords
timed_rule pseudoHeader
timed_rule throughSeed
timed_rule maskHigh
timed_rule maskLow
timed_rule addByte
timed_rule Masked.useByte
timed_rule ByteInput.high
timed_rule ByteInput.low
timed_rule ByteInput.odd
timed_rule ByteInput.pair
timed_rule pairTest
timed_rule oddTest
timed_rule Leaf.back
timed_rule advancePair
timed_rule tcpStart
timed_rule Walk.pair
timed_rule Walk.lastTest
timed_rule Walk.lastByte

open Kernel.Spec Kernel.Spec.Platform
variable {D : Addr → Prop} {x y : View} {id off n i k : Nat} {f : ByteArray} {acc : Word}

theorem Walk.loop (s : Walk D x id off f n 0x207737 i acc y)
    (remaining : i+k = f.size) (bound : f.size ≤ 1514) :
    Leaf D (tcpLoopPCs k) y
      (Walk D x id off f n 0x207794 (f.size - k%2) (bitsLoop f n i k acc))
    := by
  induction k using Nat.strongRecOn generalizing i acc y with
  | ind k ih =>
    match k with
    | 0 =>
      have last := Walk.lastTest s (by omega) (by omega) bound
      rw [ite_eq_left (by omega)] at last
      rw [tcpLoopPCs,bitsLoop]
      rw [show f.size - 0%2 = i by omega]
      exact last
    | 1 =>
      rw [tcpLoopPCs,bitsLoop]
      rw [show f.size - 1%2 = i by omega]
      exact Walk.lastByte s remaining bound
    | k+2 =>
      rw [tcpLoopPCs,bitsLoop]
      rw [show f.size - (k+2)%2 = f.size - k%2 by omega]
      exact (Walk.pair s (by omega) bound).bind fun _ next => ih k (by omega) next (by omega)

timed_rule throughVerdict
timed_rule answer
timed_rule clearScratch
timed_rule returnStep
timed_rule Verdict.finish
timed_rule sizeBranch
timed_rule sizeCompare
timed_rule sizeGuard
timed_rule validCall
timed_rule shortLeaf
timed_rule rejectLeaf
timed_rule fullCall
end Kernel.Proofs.Direct.IngressFilter.Timed
